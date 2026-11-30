-- Prove2me | Theorems.hex_6f.hex_54.Thm_Nikodym_Scaffold_digits_eq_zero
-- name    : Nikodym.Scaffold.digits_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:03.332412+00:00
-- url     : https://prove2.me/theorems/6f546fe4-47d0-4b42-94c1-71b22bfb709d
-- title:
--   Scaffold: digits eq zero
-- statement:
--   Blueprint D01: mixed-radix digit lemma. If `θ √n < 1`, all radices are `≥ 1`,
--   `β i ∈ box (θ * Q i)` for all `i` and `∑ i, D Q i * β i = 0`, then `β = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L183-L211
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L183-L211

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.digits_eq_zero (h : Scaffold b σ φ K₀ K₁) {θ : ℝ}
    (hθ : θ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i)
    (β : Fin k → R) (hβ : ∀ i, β i ∈ box σ (θ * Q i))
    (hsum : ∑ i, (D Q i : R) * β i = 0) : β = 0 := by sorry
