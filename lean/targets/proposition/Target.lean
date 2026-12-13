import Mathlib

structure SquareTile where
  left : ℝ
  bottom : ℝ
  side : ℕ

def SquareTile.covers (tile : SquareTile) (x y : ℝ) : Prop :=
  tile.left ≤ x ∧ x < tile.left + tile.side ∧
  tile.bottom ≤ y ∧ y < tile.bottom + tile.side

def SquareTiling (h w : ℕ) (tiles : Finset SquareTile) : Prop :=
  (∀ t ∈ tiles, 0 < t.side ∧ 0 ≤ t.left ∧ 0 ≤ t.bottom ∧
    t.left + t.side ≤ w ∧ t.bottom + t.side ≤ h) ∧
  ∀ x y : ℝ, 0 ≤ x → x < w → 0 ≤ y → y < h →
    ∃! t : SquareTile, t ∈ tiles ∧ t.covers x y

def SquareTileable (allow : ℕ → Prop) (h w : ℕ) : Prop :=
  ∃ tiles : Finset SquareTile, SquareTiling h w tiles ∧ ∀ t ∈ tiles, allow t.side

def needsSevenTile (h w : ℕ) : Prop :=
  SquareTileable (fun s => 2 ≤ s) h w ∧
  ¬ SquareTileable (fun s => 2 ≤ s ∧ s ≠ 7) h w

def allow235 (s : ℕ) : Prop := s = 2 ∨ s = 3 ∨ s = 5

def allow2357 (s : ℕ) : Prop := allow235 s ∨ s = 7

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, SquareTileable allow235 7 n ↔ ∃ a b c : ℕ, n = 6*a + 10*b + 13*c) ∧
  (∀ n : ℕ, SquareTileable allow2357 7 n ↔ ∃ a b c : ℕ, n = 6*a + 7*b + 10*c)
