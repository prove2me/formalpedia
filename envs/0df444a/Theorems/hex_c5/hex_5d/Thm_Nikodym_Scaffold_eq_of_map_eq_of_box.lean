-- Prove2me | Theorems.hex_c5.hex_5d.Thm_Nikodym_Scaffold_eq_of_map_eq_of_box
-- name    : Nikodym.Scaffold.eq_of_map_eq_of_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:05:08.876073+00:00
-- url     : https://prove2.me/theorems/c55de05d-aeaf-5119-8ae8-4e9b4cf05239
-- title:
--   Scaffold: eq of map eq of box
-- statement:
--   Blueprint T01a: `φ` is injective on any box of radius `T` with `2 T < M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L173-L180
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L173-L180

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}

theorem Nikodym.Scaffold.eq_of_map_eq_of_box (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : 2 * T < Params.M n q)
    {x y : R} (hx : ∀ i, |σ i x| ≤ T) (hy : ∀ i, |σ i y| ≤ T) (hxy : φ x = φ y) : x = y := by sorry
