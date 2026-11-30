-- Prove2me | Theorems.hex_d8.hex_d1.Thm_Nikodym_Scaffold_eq_zero_of_map_eq_zero_of_lt_M
-- name    : Nikodym.Scaffold.eq_zero_of_map_eq_zero_of_lt_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:04:00.984328+00:00
-- url     : https://prove2.me/theorems/d8d13b86-02da-5abe-86bf-4e57a9f65c2c
-- title:
--   Scaffold: eq zero of map eq zero of lt M
-- statement:
--   Blueprint T01a: if `x ∈ box T` with `T < M` and `φ x = 0` then `x = 0`, since
--   `∏ i, |σ i x| ≤ T ^ n < M ^ n ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L158-L170
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L158-L170

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}

theorem Nikodym.Scaffold.eq_zero_of_map_eq_zero_of_lt_M (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : T < Params.M n q)
    {x : R} (hx : ∀ i, |σ i x| ≤ T) (h0 : φ x = 0) : x = 0 := by sorry
