import Target

private lemma row_separation {h w : ℕ} {tiles : Finset SquareTile} {a b : SquareTile}
    (tiling : SquareTiling h w tiles) (ha : a ∈ tiles) (hb : b ∈ tiles) (hne : a ≠ b)
    {y : ℝ} (hya : a.bottom ≤ y ∧ y < a.bottom + a.side)
    (hyb : b.bottom ≤ y ∧ y < b.bottom + b.side) :
    a.left + a.side ≤ b.left ∨ b.left + b.side ≤ a.left := by
  by_contra! hoverlap
  obtain ⟨has, hal, hab, haw, hah⟩ := tiling.1 a ha
  obtain ⟨hbs, hbl, hbb, hbw, hbh⟩ := tiling.1 b hb
  let x := max a.left b.left
  have haSide : (0 : ℝ) < a.side := by exact_mod_cast has
  have hbSide : (0 : ℝ) < b.side := by exact_mod_cast hbs
  have hxA : x < a.left + a.side := max_lt (by linarith) hoverlap.1
  have hxB : x < b.left + b.side := max_lt hoverlap.2 (by linarith)
  obtain ⟨c, _, hunique⟩ := tiling.2 x y
    (hal.trans (le_max_left _ _)) (hxA.trans_le haw)
    (hab.trans hya.1) (hya.2.trans_le hah)
  have hac := hunique a ⟨ha, le_max_left _ _, hxA, hya.1, hya.2⟩
  have hbc := hunique b ⟨hb, le_max_right _ _, hxB, hyb.1, hyb.2⟩
  exact hne (hac.trans hbc.symm)

private lemma integral_cover_at_nat_x {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) {y : ℝ} (hy : 0 ≤ y) (hyh : y < h)
    (n : ℕ) (hn : n < w) :
    ∃ t ∈ tiles, t.covers n y ∧ ∃ k : ℕ, t.left = k := by
  induction n with
  | zero =>
    have hw : (0 : ℝ) < w := by exact_mod_cast hn
    obtain ⟨t, ⟨ht, hc⟩, _⟩ := tiling.2 0 y le_rfl hw hy hyh
    have hz := (tiling.1 t ht).2.1
    exact ⟨t, ht, by simpa using hc, 0, by simpa using le_antisymm hc.1 hz⟩
  | succ n ih =>
    obtain ⟨a, ha, hac, k, hk⟩ := ih (by omega)
    have hcast : (n.succ : ℝ) = (n : ℝ) + 1 := Nat.cast_succ _
    have haBound : n < k + a.side := by
      have hc := hac.2.1
      rw [hk, ← Nat.cast_add] at hc
      exact_mod_cast hc
    by_cases hsame : n + 1 < k + a.side
    · have hsameR : (n.succ : ℝ) < ((k + a.side : ℕ) : ℝ) := by exact_mod_cast hsame
      refine ⟨a, ha, ⟨?_, ?_, hac.2.2⟩, k, hk⟩
      · rw [hcast]
        linarith [hac.1]
      · simpa only [hk, Nat.cast_add, Nat.cast_succ, Nat.cast_one] using hsameR
    · have haRight : a.left + a.side = (n.succ : ℝ) := by
        rw [hk, ← Nat.cast_add]
        exact_mod_cast (show k + a.side = n.succ by omega)
      have hnR : (n.succ : ℝ) < w := by exact_mod_cast hn
      obtain ⟨b, ⟨hb, hbc⟩, _⟩ := tiling.2 n.succ y (by positivity) hnR hy hyh
      have hne : a ≠ b := by
        intro he
        subst b
        exact (ne_of_lt hbc.2.1) haRight.symm
      have hab := row_separation tiling ha hb hne hac.2.2 hbc.2.2
      refine ⟨b, hb, hbc, n.succ, ?_⟩
      rcases hab with hab | hba
      · linarith [hbc.1]
      · have hc := hbc.2.1
        linarith [hac.1]

/-- Integer side lengths force integer left coordinates in an exact tiling. -/
private theorem exists_nat_left {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) (t : SquareTile) (ht : t ∈ tiles) :
    ∃ n : ℕ, t.left = n := by
  obtain ⟨hp, hx, hy, hxw, hyh⟩ := tiling.1 t ht
  have hpR : (0 : ℝ) < t.side := by exact_mod_cast hp
  have hxl : t.left < (w : ℝ) := by linarith
  have hyl : t.bottom < (h : ℝ) := by linarith
  let j := ⌊t.left⌋₊
  have hj : j < w := (Nat.floor_lt hx).2 hxl
  obtain ⟨a, ha, hac, k, hk⟩ := integral_cover_at_nat_x tiling hy hyl j hj
  have hl : (j : ℝ) ≤ t.left := Nat.floor_le hx
  have hu : t.left < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have haRight : j < k + a.side := by
    have hc := hac.2.1
    rw [hk, ← Nat.cast_add] at hc
    exact_mod_cast hc
  have hstep : (j : ℝ) + 1 ≤ ((k + a.side : ℕ) : ℝ) := by exact_mod_cast haRight
  have haCovers : a.covers t.left t.bottom := by
    refine ⟨hac.1.trans hl, ?_, hac.2.2⟩
    rw [hk, ← Nat.cast_add]
    exact hu.trans_le hstep
  obtain ⟨s, _, huniq⟩ := tiling.2 t.left t.bottom hx hxl hy hyl
  have htCovers : t.covers t.left t.bottom := ⟨le_rfl, by linarith, le_rfl, by linarith⟩
  have hat : a = t := (huniq a ⟨ha, haCovers⟩).trans (huniq t ⟨ht, htCovers⟩).symm
  exact ⟨k, hat ▸ hk⟩

private def transposeTile : SquareTile ↪ SquareTile where
  toFun t := ⟨t.bottom, t.left, t.side⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hb, hl, hs⟩ := SquareTile.mk.inj h
    exact (SquareTile.mk.injEq ..).mpr ⟨hl, hb, hs⟩

private theorem transpose_bounds {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) : SquareTiling w h (tiles.map transposeTile) := by
  have htCov (t : SquareTile) (x y : ℝ) : (transposeTile t).covers x y ↔ t.covers y x := by
    change (t.bottom ≤ x ∧ x < t.bottom + t.side ∧ t.left ≤ y ∧ y < t.left + t.side) ↔
      (t.left ≤ y ∧ y < t.left + t.side ∧ t.bottom ≤ x ∧ x < t.bottom + t.side)
    tauto
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hp, hl, hb, hw, hh⟩ := tiling.1 s hs
    exact ⟨hp, hb, hl, hh, hw⟩
  · intro x y hx hX hy hY
    obtain ⟨t, ⟨ht, hc⟩, huniq⟩ := tiling.2 y x hy hY hx hX
    refine ⟨transposeTile t, ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, (htCov t x y).2 hc⟩, ?_⟩
    rintro s ⟨hs, hsc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact congrArg transposeTile (huniq a ⟨ha, (htCov a x y).1 hsc⟩)

/-- Integer side lengths also force integer bottom coordinates. -/
private theorem exists_nat_bottom {h w : ℕ} {tiles : Finset SquareTile}
    (tiling : SquareTiling h w tiles) (t : SquareTile) (ht : t ∈ tiles) :
    ∃ n : ℕ, t.bottom = n :=
  exists_nat_left (transpose_bounds tiling) (transposeTile t) (Finset.mem_map.mpr ⟨t, ht, rfl⟩)

private structure GridTile where
  x : ℕ
  y : ℕ
  size : ℕ
  deriving DecidableEq

private def realTile : GridTile ↪ SquareTile where
  toFun t := ⟨t.x, t.y, t.size⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hx, hy, hs⟩ := SquareTile.mk.inj h
    exact (GridTile.mk.injEq ..).mpr ⟨by exact_mod_cast hx, by exact_mod_cast hy, hs⟩

private def GridTile.covers (t : GridTile) (i j : ℕ) : Prop :=
  t.x ≤ i ∧ i < t.x + t.size ∧ t.y ≤ j ∧ j < t.y + t.size

private instance (t : GridTile) (i j : ℕ) : Decidable (t.covers i j) := by
  unfold GridTile.covers
  infer_instance

private theorem tile_of_grid {allow : ℕ → Prop} {h w : ℕ} (tiles : Finset GridTile)
    (positive : ∀ s, allow s → 0 < s)
    (hbound : ∀ t ∈ tiles, allow t.size ∧ t.x + t.size ≤ w ∧ t.y + t.size ≤ h)
    (hcover : ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j) :
    SquareTileable allow h w := by
  classical
  have cover_iff (t : GridTile) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (realTile t).covers x y ↔ t.covers ⌊x⌋₊ ⌊y⌋₊ := by
    change ((t.x : ℝ) ≤ x ∧ x < (t.x : ℝ) + t.size ∧
      (t.y : ℝ) ≤ y ∧ y < (t.y : ℝ) + t.size) ↔ t.covers ⌊x⌋₊ ⌊y⌋₊
    simp only [GridTile.covers, ← Nat.cast_add,
      Nat.le_floor_iff hx, Nat.le_floor_iff hy, Nat.floor_lt hx, Nat.floor_lt hy]
  refine ⟨tiles.map realTile, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨ha₀, hx, hy⟩ := hbound a ha
    change 0 < a.size ∧ (0 : ℝ) ≤ a.x ∧ (0 : ℝ) ≤ a.y ∧
      (a.x : ℝ) + a.size ≤ w ∧ (a.y : ℝ) + a.size ≤ h
    exact ⟨positive a.size ha₀, by positivity, by positivity,
      by exact_mod_cast hx, by exact_mod_cast hy⟩
  · intro x y hx hxw hy hyh
    let i : Fin w := ⟨⌊x⌋₊, (Nat.floor_lt hx).2 hxw⟩
    let j : Fin h := ⟨⌊y⌋₊, (Nat.floor_lt hy).2 hyh⟩
    obtain ⟨s, hsc, huniq⟩ := hcover i j
    refine ⟨realTile s, ⟨Finset.mem_map.mpr ⟨s, s.property, rfl⟩, (cover_iff s x y hx hy).2 hsc⟩, ?_⟩
    rintro t ⟨ht, htc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact congrArg (fun tile : tiles => realTile tile) (huniq ⟨a, ha⟩ ((cover_iff a x y hx hy).1 htc))
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact (hbound a ha).1

private def CertifiedGrid (allow : ℕ → Prop) (h w : ℕ) (tiles : Finset GridTile) : Prop :=
  (∀ t ∈ tiles, allow t.size ∧ t.x + t.size ≤ w ∧ t.y + t.size ≤ h) ∧
    ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j

private theorem squareTileable_iff_certifiedGrid {allow : ℕ → Prop} {h w : ℕ}
    (positive : ∀ s, allow s → 0 < s) :
    SquareTileable allow h w ↔ ∃ tiles, CertifiedGrid allow h w tiles := by
  classical
  refine ⟨?_, fun ⟨tiles, hb, hc⟩ => tile_of_grid tiles positive hb hc⟩
  rintro ⟨S, hS, hallowS⟩
  have hintegral (t : S) : ∃ a : GridTile, realTile a = t.val := by
    obtain ⟨⟨l, b, s⟩, ht⟩ := t
    obtain ⟨x, hx⟩ := exists_nat_left hS ⟨l, b, s⟩ ht
    obtain ⟨y, hy⟩ := exists_nat_bottom hS ⟨l, b, s⟩ ht
    refine ⟨⟨x, y, s⟩, ?_⟩
    exact (SquareTile.mk.injEq ..).mpr ⟨hx.symm, hy.symm, rfl⟩
  choose ofReal hofReal using hintegral
  let cells := S.attach.image ofReal
  have hmem (a : GridTile) : a ∈ cells ↔ realTile a ∈ S := by
    constructor
    · intro ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hofReal b]
      exact b.property
    · intro ha
      refine Finset.mem_image.mpr ⟨⟨realTile a, ha⟩, by simp, ?_⟩
      exact realTile.injective (hofReal _)
  have aligns (t : GridTile) (x y : ℕ) : (realTile t).covers x y ↔ t.covers x y := by
    change ((t.x : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (t.x : ℝ) + t.size ∧
      (t.y : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < (t.y : ℝ) + t.size) ↔ t.covers x y
    simp only [GridTile.covers, ← Nat.cast_add, Nat.cast_le, Nat.cast_lt]
  refine ⟨cells, ?_, ?_⟩
  · intro a ha
    have hreal := (hmem a).1 ha
    obtain ⟨_, _, _, hx, hy⟩ := hS.1 (realTile a) hreal
    change (a.x : ℝ) + a.size ≤ w at hx
    change (a.y : ℝ) + a.size ≤ h at hy
    exact ⟨hallowS (realTile a) hreal, by exact_mod_cast hx, by exact_mod_cast hy⟩
  · intro i j
    obtain ⟨a, ⟨ha, hac⟩, hu⟩ := hS.2 i.val j.val (by positivity)
      (by exact_mod_cast i.isLt) (by positivity) (by exact_mod_cast j.isLt)
    let t := ofReal ⟨a, ha⟩
    have hreal : realTile t = a := hofReal ⟨a, ha⟩
    have htc : (realTile t).covers i.val j.val := hreal.symm ▸ hac
    have ht : t ∈ cells := (hmem t).2 (hreal.symm ▸ ha)
    refine ⟨⟨t, ht⟩, (aligns t i.val j.val).1 htc, ?_⟩
    intro b hb
    apply Subtype.ext
    apply realTile.injective
    change realTile b.val = realTile t
    rw [hreal]
    exact hu (realTile b.val) ⟨(hmem b.val).1 b.property, (aligns b.val i.val j.val).2 hb⟩

private def cells (h w : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range w ×ˢ Finset.range h

private def tileCells (t : GridTile) : Finset (ℕ × ℕ) :=
  Finset.Ico t.x (t.x + t.size) ×ˢ Finset.Ico t.y (t.y + t.size)

private theorem mem_tileCells {t : GridTile} {p : ℕ × ℕ} :
    p ∈ tileCells t ↔ t.x ≤ p.1 ∧ p.1 < t.x + t.size ∧
      t.y ≤ p.2 ∧ p.2 < t.y + t.size := by
  rcases p with ⟨x, y⟩
  simp [tileCells, and_assoc]

private theorem sum_cells_as_tiles {h w : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (ht : CertifiedGrid allow h w tiles) (weight : ℕ × ℕ → ℤ) :
    ∑ q ∈ cells h w, weight q = ∑ t ∈ tiles, ∑ q ∈ tileCells t, weight q := by
  classical
  have inside {t : GridTile} (hm : t ∈ tiles) {p : ℕ × ℕ} (hp : p ∈ tileCells t) :
      p ∈ cells h w := by
    obtain ⟨_, hx, hy⟩ := ht.1 t hm
    have hp' := mem_tileCells.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hp'.2.1.trans_le hx), Finset.mem_range.mpr (hp'.2.2.2.trans_le hy)⟩
  have same : tiles.biUnion tileCells = cells h w := by
    ext p
    constructor
    · intro hp
      obtain ⟨t, ht, hp⟩ := Finset.mem_biUnion.mp hp
      exact inside ht hp
    · intro hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      obtain ⟨t, hcover, _⟩ := ht.2 ⟨p.1, Finset.mem_range.mp hx⟩ ⟨p.2, Finset.mem_range.mp hy⟩
      exact Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hcover.1, hcover.2.1⟩, Finset.mem_Ico.mpr hcover.2.2⟩⟩
  have hdis : Set.PairwiseDisjoint (↑tiles) tileCells := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    have hc := Finset.mem_product.mp (inside ha hpa)
    obtain ⟨t, _, huniq⟩ := ht.2 ⟨p.1, Finset.mem_range.mp hc.1⟩ ⟨p.2, Finset.mem_range.mp hc.2⟩
    have h_a := huniq ⟨a, ha⟩ (mem_tileCells.mp hpa)
    have h_b := huniq ⟨b, hb⟩ (mem_tileCells.mp hpb)
    exact hab (congrArg Subtype.val (h_a.trans h_b.symm))
  rw [← same, Finset.sum_biUnion hdis]

private def legal (s : ℕ) : Prop := s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 7

private def bySize (tiles : Finset GridTile) (s : ℕ) : Finset GridTile :=
  tiles.filter (fun t => t.size = s)

private theorem sum_by_size (tiles : Finset GridTile) (hsize : ∀ t ∈ tiles, legal t.size)
    (f : ℕ → ℕ) :
    (∑ t ∈ tiles, f t.size) =
      f 2 * (bySize tiles 2).card + f 3 * (bySize tiles 3).card +
      f 5 * (bySize tiles 5).card + f 7 * (bySize tiles 7).card := by
  have point (t : GridTile) (ht : t ∈ tiles) :
      f t.size = (if t.size = 2 then f 2 else 0) + (if t.size = 3 then f 3 else 0) +
        (if t.size = 5 then f 5 else 0) + (if t.size = 7 then f 7 else 0) := by
    have hs := hsize t ht
    rcases hs with h | h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl point, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [bySize, Nat.mul_comm]

private def xSupport (t : GridTile) : Finset ℕ := Finset.Ico t.x (t.x + t.size)

private def ySupport (t : GridTile) : Finset ℕ := Finset.Ico t.y (t.y + t.size)

private def vertical (tiles : Finset GridTile) (x : ℕ) : Finset GridTile :=
  tiles.filter (fun t => x ∈ xSupport t)

private def odds (tiles : Finset GridTile) : Finset GridTile :=
  tiles.filter (fun t => t.size ≠ 2)

private theorem y_section {n x : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles)
    (hx : x < n) : (∑ t ∈ vertical tiles x, t.size) = 7 := by
  have unionEq : (vertical tiles x).biUnion ySupport = Finset.range 7 := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, hm, hyt⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hyt).2.trans_le
        (ht.1 t (Finset.mem_filter.mp hm).1).2.2)
    · intro hy
      obtain ⟨t, hc, _⟩ := ht.2 ⟨x, hx⟩ ⟨y, Finset.mem_range.mp hy⟩
      exact Finset.mem_biUnion.mpr ⟨t.val,
        Finset.mem_filter.mpr ⟨t.property, Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩⟩,
        Finset.mem_Ico.mpr hc.2.2⟩
  have hd : Set.PairwiseDisjoint (↑(vertical tiles x)) ySupport := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr fun y hay hby => ?_
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp (show a ∈ vertical tiles x from ha)
    obtain ⟨hb, hbx⟩ := Finset.mem_filter.mp (show b ∈ vertical tiles x from hb)
    have hy : y < 7 := ((Finset.mem_Ico.mp hay).2).trans_le (ht.1 a ha).2.2
    obtain ⟨t, _, hu⟩ := ht.2 ⟨x, hx⟩ ⟨y, hy⟩
    have hax' := Finset.mem_Ico.mp hax
    have hbx' := Finset.mem_Ico.mp hbx
    have hₐ := hu ⟨a, ha⟩ ⟨hax'.1, hax'.2, Finset.mem_Ico.mp hay⟩
    have h_b := hu ⟨b, hb⟩ ⟨hbx'.1, hbx'.2, Finset.mem_Ico.mp hby⟩
    exact hne (congrArg Subtype.val (hₐ.trans h_b.symm))
  have hc := Finset.card_biUnion hd
  rw [unionEq, Finset.card_range] at hc
  simpa [ySupport, Nat.card_Ico] using hc.symm

private theorem odd_column {n x : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 7 n tiles) (hx : x < n) : (odds (vertical tiles x)).card = 1 := by
  let S := vertical tiles x
  have hs (t : GridTile) (hm : t ∈ S) : legal t.size :=
    (ht.1 t (Finset.mem_filter.mp hm).1).1
  have counts := sum_by_size S hs id
  have total := y_section ht hx
  change (∑ t ∈ S, t.size) = 7 at total
  change (∑ t ∈ S, t.size) = _ at counts
  have marked := sum_by_size S hs (fun s => if s ≠ 2 then 1 else 0)
  norm_num at marked
  simp only [id_eq] at counts
  have cardEq : (odds S).card = (bySize S 3).card + (bySize S 5).card + (bySize S 7).card := by
    rw [odds, Finset.card_eq_sum_ones, Finset.sum_filter]
    simpa only [ite_not] using marked
  rw [cardEq]
  omega

private theorem width_odd_tiles {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 7 n tiles) : n = (∑ t ∈ odds tiles, t.size) := by
  have hcard (x : ℕ) (hx : x < n) : ((odds tiles).filter (fun t => x ∈ xSupport t)).card = 1 := by
    have hsame : (odds tiles).filter (fun t => x ∈ xSupport t) = odds (vertical tiles x) := by
      ext t
      simp [odds, vertical, and_assoc, and_comm]
    rw [hsame]
    exact odd_column ht hx
  have hUnion : (odds tiles).biUnion xSupport = Finset.range n := by
    ext x
    constructor
    · intro hm
      obtain ⟨t, hmt, htx⟩ := Finset.mem_biUnion.mp hm
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp htx).2.trans_le
        (ht.1 t (Finset.mem_filter.mp hmt).1).2.1)
    · intro hx
      obtain ⟨t, hEq⟩ := Finset.card_eq_one.mp (hcard x (Finset.mem_range.mp hx))
      have hm : t ∈ (odds tiles).filter (fun t => x ∈ xSupport t) := by rw [hEq]; simp
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mp hm⟩
  have hd : Set.PairwiseDisjoint (↑(odds tiles)) xSupport := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
    have hn : x < n := (Finset.mem_Ico.mp hxa).2.trans_le
      (ht.1 a (Finset.mem_filter.mp (show a ∈ odds tiles from ha)).1).2.1
    obtain ⟨t, heq⟩ := Finset.card_eq_one.mp (hcard x hn)
    have ha' : a ∈ (odds tiles).filter (fun t => x ∈ xSupport t) := Finset.mem_filter.mpr ⟨ha, hxa⟩
    have hb' : b ∈ (odds tiles).filter (fun t => x ∈ xSupport t) := Finset.mem_filter.mpr ⟨hb, hxb⟩
    rw [heq] at ha' hb'
    exact hne ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm)
  have h := Finset.card_biUnion hd
  rw [hUnion, Finset.card_range] at h
  simpa [xSupport, Nat.card_Ico] using h


private theorem vert_disjoint {h n : ℕ} {allow : ℕ → Prop} {tiles : Finset GridTile}
    (hgrid : CertifiedGrid allow h n tiles) {a b : GridTile} (ha : a ∈ tiles)
    (hb : b ∈ tiles) (hne : a ≠ b) {x : ℕ}
    (hxa : a.x ≤ x ∧ x < a.x + a.size) (hxb : b.x ≤ x ∧ x < b.x + b.size) :
    a.y + a.size ≤ b.y ∨ b.y + b.size ≤ a.y := by
  by_contra! hoverlap
  obtain ⟨_, ax, ay⟩ := hgrid.1 a ha
  obtain ⟨_, _, by'⟩ := hgrid.1 b hb
  have apos : 0 < a.size := by omega
  have bpos : 0 < b.size := by omega
  let y := max a.y b.y
  have hya : y < a.y + a.size := max_lt (by omega) hoverlap.1
  have hyb : y < b.y + b.size := max_lt hoverlap.2 (by omega)
  let i : Fin n := ⟨x, hxa.2.trans_le ax⟩
  let j : Fin h := ⟨y, hya.trans_le ay⟩
  obtain ⟨_, _, huniq⟩ := hgrid.2 i j
  have hea := huniq ⟨a, ha⟩ ⟨hxa.1, hxa.2, le_max_left _ _, hya⟩
  have heb := huniq ⟨b, hb⟩ ⟨hxb.1, hxb.2, le_max_right _ _, hyb⟩
  exact hne (congrArg Subtype.val (hea.trans heb.symm))

private theorem five_y {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles)
    {a : GridTile} (ha : a ∈ tiles) (hsize : a.size = 5) : a.y = 0 ∨ a.y = 2 := by
  obtain ⟨_, ax, ay⟩ := ht.1 a ha
  by_contra! hn
  have hay : a.y = 1 := by omega
  have hax : a.x < n := by omega
  obtain ⟨b, hcov, _⟩ := ht.2 ⟨a.x, hax⟩ ⟨0, by decide⟩
  have hbY : b.val.y = 0 := Nat.eq_zero_of_le_zero hcov.2.2.1
  have hne : a ≠ b.val := by
    intro he
    rw [← he] at hbY
    omega
  have hd := vert_disjoint ht ha b.property hne
    (show a.x ≤ a.x ∧ a.x < a.x + a.size from ⟨le_rfl, by omega⟩)
    (show b.val.x ≤ a.x ∧ a.x < b.val.x + b.val.size from ⟨hcov.1, hcov.2.1⟩)
  have hsizeB := (ht.1 b.val b.property).1
  unfold legal at hsizeB
  omega

private def mark (reverse : Bool) (row : ℕ) : ℤ :=
  if (if reverse then 6 - row else row) % 3 = 1 then 0 else 1

private def edgeFive (reverse : Bool) (tiles : Finset GridTile) : Finset GridTile :=
  tiles.filter (fun t => t.size = 5 ∧ t.y = if reverse then 2 else 0)

private theorem small_tile_mark (reverse : Bool) (y s : Fin 8)
    (hsize : s.val = 2 ∨ s.val = 3 ∨ s.val = 5 ∨ s.val = 7)
    (hfit : y.val + s.val ≤ 7) (hfive : s.val = 5 → y.val = 0 ∨ y.val = 2) :
    (2 : ℤ) ∣ (s.val : ℤ) * (∑ j ∈ Finset.Ico y.val (y.val + s.val), mark reverse j) -
      (if s.val = 5 ∧ y.val = (if reverse then 2 else 0) then 1 else 0) -
      (if s.val = 7 then 1 else 0) := by
  revert reverse y s
  decide +kernel

private theorem marked_rows (reverse : Bool) :
    (∑ j ∈ Finset.range 7, mark reverse j) = 5 := by
  cases reverse <;> decide

private theorem marked_tile {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles)
    (reverse : Bool) (t : GridTile) (hm : t ∈ tiles) :
    (2 : ℤ) ∣ (∑ p ∈ tileCells t, mark reverse p.2) -
      (if t.size = 5 ∧ t.y = (if reverse then 2 else 0) then 1 else 0) -
      (if t.size = 7 then 1 else 0) := by
  have hf := (ht.1 t hm).2.2
  have hs := (ht.1 t hm).1
  have ex := small_tile_mark reverse ⟨t.y, by omega⟩ ⟨t.size, by omega⟩ hs hf (five_y ht hm)
  rw [tileCells, Finset.sum_product]
  simpa [Nat.card_Ico] using ex

private theorem marked_parity {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid legal 7 n tiles) (reverse : Bool) :
    n % 2 = ((edgeFive reverse tiles).card + (bySize tiles 7).card) % 2 := by
  have h := Finset.dvd_sum (marked_tile ht reverse)
  have rcount : (∑ p ∈ cells 7 n, mark reverse p.2) = (n : ℤ) * 5 := by
    rw [cells, Finset.sum_product]
    simp [marked_rows]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_cells_as_tiles ht, rcount,
    ← Finset.sum_filter, ← Finset.sum_filter] at h
  norm_num [edgeFive, bySize] at h
  change (2 : ℤ) ∣ (n : ℤ) * 5 - ((edgeFive reverse tiles).card : ℤ) -
    ((bySize tiles 7).card : ℤ) at h
  omega

private theorem edgeFive_count {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles) :
    (bySize tiles 5).card = (edgeFive false tiles).card + (edgeFive true tiles).card := by
  have hd : Disjoint (edgeFive false tiles) (edgeFive true tiles) := by
    refine Finset.disjoint_left.mpr fun t h₀ h₂ => ?_
    have hy0 : t.y = 0 := ((Finset.mem_filter.mp h₀).2).2
    have hy2 : t.y = 2 := ((Finset.mem_filter.mp h₂).2).2
    omega
  have hu : bySize tiles 5 = edgeFive false tiles ∪ edgeFive true tiles := by
    ext t
    simp only [bySize, edgeFive, Finset.mem_filter, Finset.mem_union, Bool.false_eq_true,
      ite_false, ite_true]
    constructor
    · rintro ⟨hm, hs⟩
      rcases five_y ht hm hs with h | h
      · exact Or.inl ⟨hm, hs, h⟩
      · exact Or.inr ⟨hm, hs, h⟩
    · rintro (⟨hm, hs, _⟩ | ⟨hm, hs, _⟩) <;> exact ⟨hm, hs⟩
  rw [hu, Finset.card_union_of_disjoint hd]

private theorem odd_size_counts {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles) :
    n = 3 * (bySize tiles 3).card + 5 * (bySize tiles 5).card + 7 * (bySize tiles 7).card := by
  have h := width_odd_tiles ht
  rw [odds, Finset.sum_filter] at h
  rw [h]
  have hs := sum_by_size tiles (fun t hm => (ht.1 t hm).1) (fun s => if s ≠ 2 then s else 0)
  norm_num at hs ⊢
  exact hs

private theorem base_generators {n a p q c : ℕ} (hn : n = 3 * a + 5 * (p + q) + 7 * c)
    (hp : n % 2 = (p + c) % 2) (hq : n % 2 = (q + c) % 2) :
    ∃ i j k : ℕ, n = 6 * i + 10 * j + 13 * k + 7 * c := by
  by_cases he : a % 2 = 0
  · exact ⟨a / 2, (p + q) / 2, 0, by omega⟩
  · have hp' : 1 ≤ p := by omega
    have hq' : 1 ≤ q := by omega
    exact ⟨(a - 1) / 2, (p + q - 2) / 2, 1, by omega⟩

private theorem seven_counted {n : ℕ} {tiles : Finset GridTile} (ht : CertifiedGrid legal 7 n tiles) :
    ∃ i j k : ℕ, n = 6 * i + 10 * j + 13 * k + 7 * (bySize tiles 7).card := by
  have h := odd_size_counts ht
  rw [edgeFive_count ht] at h
  exact base_generators h (marked_parity ht false) (marked_parity ht true)

private def shiftRight (w : ℕ) : SquareTile ↪ SquareTile where
  toFun t := { t with left := t.left + w }
  inj' := by
    rintro ⟨l, b, s⟩ ⟨l', b', s'⟩ heq
    cases SquareTile.mk.inj heq with
    | intro hl hs =>
      obtain ⟨hb, hside⟩ := hs
      have he : l = l' := add_right_cancel hl
      exact SquareTile.mk.injEq .. |>.mpr ⟨he, hb, hside⟩

private theorem append_tiling {allow : ℕ → Prop} {h u v : ℕ}
    (hu : SquareTileable allow h u) (hv : SquareTileable allow h v) :
    SquareTileable allow h (u + v) := by
  classical
  obtain ⟨A, hA, hallowA⟩ := hu
  obtain ⟨B, hB, hallowB⟩ := hv
  let S := A ∪ B.map (shiftRight u)
  have memS (t : SquareTile) : t ∈ S ↔ t ∈ A ∨ ∃ b ∈ B, shiftRight u b = t := by
    simp [S]
  have shifted (b : SquareTile) (x y : ℝ) :
      (shiftRight u b).covers x y ↔ b.covers (x - u) y := by
    change
      (b.left + u ≤ x ∧ x < b.left + u + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side) ↔
        (b.left ≤ x - u ∧ x - u < b.left + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side)
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, h₃, h₄⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [memS] at ht
    obtain ht | ⟨b, hb, rfl⟩ := ht
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hA.1 t ht
      exact ⟨hs, hl, hf, hw.trans (by exact_mod_cast Nat.le_add_right u v), hh⟩
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hB.1 b hb
      change 0 < b.side ∧ 0 ≤ b.left + u ∧ 0 ≤ b.bottom ∧
        b.left + u + b.side ≤ ((u + v : ℕ) : ℝ) ∧ b.bottom + b.side ≤ h
      rw [Nat.cast_add]
      exact ⟨hs, by positivity, hf, by linarith, hh⟩
  · intro x y hx hxw hy hyh
    rw [Nat.cast_add] at hxw
    by_cases hxu : x < (u : ℝ)
    · obtain ⟨a, ⟨ha, hac⟩, hunique⟩ := hA.2 x y hx hxu hy hyh
      refine ⟨a, ⟨(memS a).2 (Or.inl ha), hac⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
      · exact hunique t ⟨ht, htc⟩
      · have hbLeft := (hB.1 b hb).2.1
        have hxLeft := ((shifted b x y).1 htc).1
        exfalso
        linarith
    · have hxu' : (u : ℝ) ≤ x := le_of_not_gt hxu
      obtain ⟨b, ⟨hb, hbc⟩, hunique⟩ :=
        hB.2 (x - u) y (by linarith) (by linarith) hy hyh
      refine ⟨shiftRight u b, ⟨(memS _).2 (Or.inr ⟨b, hb, rfl⟩),
        (shifted b x y).2 hbc⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b', hb', rfl⟩ := (memS t).1 ht
      · have hw := (hA.1 t ht).2.2.2.1
        have hxRight := htc.2.1
        exfalso
        linarith
      · exact congrArg (shiftRight u) (hunique b' ⟨hb', (shifted b' x y).1 htc⟩)
  · intro t ht
    obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
    · exact hallowA t ht
    · exact hallowB b hb

private theorem one_column {allow : ℕ → Prop} (k q : ℕ) (hk : 0 < k)
    (hallow : allow k) : SquareTileable allow (q * k) k := by
  classical
  let t (i : ℕ) : SquareTile := ⟨0, (i : ℝ) * k, k⟩
  let tiles := (Finset.range q).image t
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ht (a : SquareTile) : a ∈ tiles ↔ ∃ i : ℕ, i < q ∧ t i = a := by
    simp [tiles]
  refine ⟨tiles, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    have hiq : ((i : ℝ) + 1) ≤ q := by exact_mod_cast hi
    refine ⟨hk, by simp [t], by simp [t]; positivity, by simp [t], ?_⟩
    simpa [t, Nat.cast_mul, add_mul] using mul_le_mul_of_nonneg_right hiq hkR.le
  · intro x y hx hxk hy hyq
    rw [Nat.cast_mul] at hyq
    have hyScaled : 0 ≤ y / (k : ℝ) := div_nonneg hy hkR.le
    let i := ⌊y / (k : ℝ)⌋₊
    have hil : (i : ℝ) ≤ y / k := Nat.floor_le hyScaled
    have hir : y / (k : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hyLower : (i : ℝ) * k ≤ y := (le_div_iff₀ hkR).1 hil
    have hyUpper : y < ((i : ℝ) + 1) * k := (div_lt_iff₀ hkR).1 hir
    have hiq : i < q := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hyLower.trans_lt hyq) hkR.le)
    refine ⟨t i, ⟨(ht _).2 ⟨i, hiq, rfl⟩, ?_⟩, ?_⟩
    · have hyUpper' : y < (i : ℝ) * k + k := by simpa [add_mul] using hyUpper
      simpa [t, SquareTile.covers] using And.intro hx (And.intro hxk (And.intro hyLower hyUpper'))
    · rintro a ⟨ha, hac⟩
      obtain ⟨j, hj, rfl⟩ := (ht a).1 ha
      have hjLower : (j : ℝ) * k ≤ y := hac.2.2.1
      have hjUpper' : y < (j : ℝ) * k + k := hac.2.2.2
      have hjUpper : y < ((j : ℝ) + 1) * k := by simpa [add_mul] using hjUpper'
      have hji : j = i := by
        rcases lt_trichotomy j i with hjlt | heq | hjgt
        · have hs : ((j : ℝ) + 1) ≤ i := by exact_mod_cast hjlt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
        · exact heq
        · have hs : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hjgt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
      rw [hji]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    exact hallow

private def swapTile : SquareTile ↪ SquareTile where
  toFun t := ⟨t.bottom, t.left, t.side⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hb, hl, hs⟩ := SquareTile.mk.inj h
    exact (SquareTile.mk.injEq ..).mpr ⟨hl, hb, hs⟩

private theorem transpose_tiling {allow : ℕ → Prop} {h w : ℕ}
    (ht : SquareTileable allow h w) : SquareTileable allow w h := by
  obtain ⟨tiles, htiles, hallow⟩ := ht
  let T := tiles.map swapTile
  have htCov (t : SquareTile) (x y : ℝ) : (swapTile t).covers x y ↔ t.covers y x := by
    change (t.bottom ≤ x ∧ x < t.bottom + t.side ∧ t.left ≤ y ∧ y < t.left + t.side) ↔
      (t.left ≤ y ∧ y < t.left + t.side ∧ t.bottom ≤ x ∧ x < t.bottom + t.side)
    tauto
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hp, hl, hb, hw, hh⟩ := htiles.1 s hs
    exact ⟨hp, hb, hl, hh, hw⟩
  · intro x y hx hX hy hY
    obtain ⟨t, ⟨ht, hc⟩, huniq⟩ := htiles.2 y x hy hY hx hX
    refine ⟨swapTile t, ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, (htCov t x y).2 hc⟩, ?_⟩
    rintro s ⟨hs, hsc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact congrArg swapTile (huniq a ⟨ha, (htCov a x y).1 hsc⟩)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact hallow s hs

private theorem stack_tiling {allow : ℕ → Prop} {a b w : ℕ}
    (ha : SquareTileable allow a w) (hb : SquareTileable allow b w) :
    SquareTileable allow (a + b) w :=
  transpose_tiling (append_tiling (transpose_tiling ha) (transpose_tiling hb))

private theorem empty_width (allow : ℕ → Prop) (h : ℕ) : SquareTileable allow h 0 := by
  refine ⟨∅, ⟨by simp, ?_⟩, by simp⟩
  intro x y hx hx0 _ _
  norm_num at hx0
  exact (not_lt_of_ge hx hx0).elim

private theorem repeat_columns {allow : ℕ → Prop} {h k : ℕ}
    (hcol : SquareTileable allow h k) (q : ℕ) : SquareTileable allow h (q * k) := by
  induction q with
  | zero => simpa using empty_width allow h
  | succ q ih => simpa [Nat.succ_mul] using append_tiling ih hcol

private theorem grid (k: ℕ) (hk : 0 < k) (hallow : allow235 k) (a b : ℕ) :
    SquareTileable allow235 (a * k) (b * k) :=
  repeat_columns (one_column k a hk hallow) b

private theorem six_high (n : ℕ) (hn : 2 ≤ n) : SquareTileable allow235 6 n := by
  have widthTwo : SquareTileable allow235 6 2 := one_column 2 3 (by decide) (Or.inl rfl)
  have widthThree : SquareTileable allow235 6 3 := one_column 3 2 (by decide) (Or.inr (Or.inl rfl))
  by_cases heven : n % 2 = 0
  · have he : (n / 2) * 2 = n := by omega
    simpa [he] using repeat_columns widthTwo (n / 2)
  · have ho : ((n - 3) / 2) * 2 + 3 = n := by omega
    simpa [ho] using append_tiling (repeat_columns widthTwo ((n - 3) / 2)) widthThree

private def seven_by_thirteen_tiles : Finset GridTile := {
  ⟨0, 2, 5⟩, ⟨8, 0, 5⟩, ⟨5, 2, 3⟩,
  ⟨0, 0, 2⟩, ⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨6, 0, 2⟩,
  ⟨5, 5, 2⟩, ⟨7, 5, 2⟩, ⟨9, 5, 2⟩, ⟨11, 5, 2⟩ }

private theorem seven_by_thirteen : SquareTileable allow235 7 13 := by
  let (k : ℕ) : Decidable (allow235 k) := by
    unfold allow235
    infer_instance
  refine tile_of_grid seven_by_thirteen_tiles (fun s hs => ?_) (by decide) ?_
  · rcases hs with h | h | h <;> omega
  have hcells (i : Fin 13) (j : Fin 7) :
      (seven_by_thirteen_tiles.filter (fun t => t.covers i j)).card = 1 := by
    revert i j
    decide
  intro i j
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hcells i j)
  have htmem : t ∈ seven_by_thirteen_tiles.filter (fun t => t.covers i j) := by
    rw [ht]
    simp
  obtain ⟨htile, hcover⟩ := Finset.mem_filter.mp htmem
  refine ⟨⟨t, htile⟩, hcover, ?_⟩
  intro s hs
  apply Subtype.ext
  have hsmem : s.val ∈ seven_by_thirteen_tiles.filter (fun t => t.covers i j) :=
    Finset.mem_filter.mpr ⟨s.property, hs⟩
  rw [ht] at hsmem
  exact Finset.mem_singleton.mp hsmem

private theorem seven_certified_widen {allow : ℕ → Prop} {n : ℕ} {tiles : Finset GridTile}
    (ht : CertifiedGrid allow 7 n tiles) (hl : ∀ s, allow s → legal s) :
    CertifiedGrid legal 7 n tiles := by
  refine ⟨?_, ht.2⟩
  intro t hm
  obtain ⟨hs, hx, hy⟩ := ht.1 t hm
  exact ⟨hl t.size hs, hx, hy⟩

private theorem seven_necessary_plain {n : ℕ} (ht : SquareTileable allow235 7 n) :
    ∃ a b c : ℕ, n = 6 * a + 10 * b + 13 * c := by
  have hp : ∀ s, allow235 s → 0 < s := by
    intro s hs
    rcases hs with hm | hm | hm <;> omega
  obtain ⟨tiles, hg⟩ := (squareTileable_iff_certifiedGrid hp).mp ht
  have actual : CertifiedGrid legal 7 n tiles :=
    seven_certified_widen hg (fun _ h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
  obtain ⟨a, b, c, he⟩ := seven_counted actual
  have h7 : (bySize tiles 7).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t hm
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hm
    have hallow := (hg.1 t ht).1
    rcases hallow with h | h | h <;> omega
  exact ⟨a, b, c, by omega⟩

private theorem seven_necessary_with_seven {n : ℕ} (ht : SquareTileable allow2357 7 n) :
    ∃ a b c : ℕ, n = 6 * a + 7 * b + 10 * c := by
  have hp : ∀ s, allow2357 s → 0 < s := by
    intro s hs
    rcases hs with ((hm | hm | hm) | hm) <;> omega
  obtain ⟨tiles, hg⟩ := (squareTileable_iff_certifiedGrid hp).mp ht
  have actual : CertifiedGrid legal 7 n tiles :=
    seven_certified_widen hg (fun _ h => by
      rcases h with ((h | h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  obtain ⟨a, b, c, he⟩ := seven_counted actual
  exact ⟨a + c, (bySize tiles 7).card + c, b, by omega⟩

private theorem seven_by_six : SquareTileable allow235 7 6 :=
  transpose_tiling (six_high 7 (by decide))

private theorem seven_by_ten : SquareTileable allow235 7 10 :=
  stack_tiling (grid 2 (by decide) (Or.inl rfl) 1 5)
    (grid 5 (by decide) (Or.inr (Or.inr rfl)) 1 2)

private theorem seven_construct_plain {n : ℕ} (h : ∃ a b c : ℕ, n = 6*a + 10*b + 13*c) :
    SquareTileable allow235 7 n := by
  obtain ⟨a, b, c, rfl⟩ := h
  simpa [Nat.mul_comm] using append_tiling
    (append_tiling (repeat_columns seven_by_six a) (repeat_columns seven_by_ten b))
    (repeat_columns seven_by_thirteen c)

private theorem seven_construct_with_seven {n : ℕ} (h : ∃ a b c : ℕ, n = 6*a + 7*b + 10*c) :
    SquareTileable allow2357 7 n := by
  have widen (w : ℕ) (h : SquareTileable allow235 7 w) : SquareTileable allow2357 7 w := by
    obtain ⟨tiles, ht, hallow⟩ := h
    exact ⟨tiles, ht, fun t hm => Or.inl (hallow t hm)⟩
  have seven : SquareTileable allow2357 7 7 := one_column 7 1 (by decide) (Or.inr rfl)
  obtain ⟨a, b, c, rfl⟩ := h
  simpa [Nat.mul_comm] using append_tiling
    (append_tiling (repeat_columns (widen 6 seven_by_six) a) (repeat_columns seven b))
    (repeat_columns (widen 10 seven_by_ten) c)

theorem wishpool_solution : wishpool_target_prop :=
  ⟨fun _ => ⟨seven_necessary_plain, seven_construct_plain⟩,
   fun _ => ⟨seven_necessary_with_seven, seven_construct_with_seven⟩⟩
