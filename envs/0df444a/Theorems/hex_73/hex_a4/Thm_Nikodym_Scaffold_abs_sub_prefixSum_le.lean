-- Prove2me | Theorems.hex_73.hex_a4.Thm_Nikodym_Scaffold_abs_sub_prefixSum_le
-- name    : Nikodym.Scaffold.abs_sub_prefixSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:43:15.437159+00:00
-- url     : https://prove2.me/theorems/73a47205-0e9b-5307-a131-e9988287c628
-- title:
--   Scaffold: abs sub prefix Sum le
-- statement:
--   Blueprint T01c: `t = yᵢ(w') - yᵢ(w)` lies in `box (2 ρ (i + 1) D_{i+2})`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L400-L407
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L400-L407

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.abs_sub_prefixSum_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (i : Fin k) (ε : ι) :
    |σ ε (prefixSum n q k w' i - prefixSum n q k w i)| ≤
      2 * ρ * (i.val + 1) * Params.D n q (i.val + 2) := by sorry
