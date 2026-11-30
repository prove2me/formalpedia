-- Prove2me | Theorems.hex_cd.hex_7d.Thm_Nikodym_Scaffold_abs_mul_sub_prefixSum_le
-- name    : Nikodym.Scaffold.abs_mul_sub_prefixSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:32.247318+00:00
-- url     : https://prove2.me/theorems/cd7de632-ae39-45e5-949b-c9434a727555
-- title:
--   Scaffold: abs mul sub prefix Sum le
-- statement:
--   Blueprint T01c: `wᵢ t` lies in `box (2 ρ² (k + 1) M)`, using `D_{i+1} Q_{i+1} ^ 2 ≤ M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L410-L438
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L410-L438

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.abs_mul_sub_prefixSum_le (S : Scaffold b σ φ K₀ K₁) (hn1 : 1 ≤ n) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) {w w' : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (w i * (prefixSum n q k w' i - prefixSum n q k w i))| ≤
      2 * ρ ^ 2 * (k + 1) * Params.M n q := by sorry
