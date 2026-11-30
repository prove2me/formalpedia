-- Prove2me | Theorems.hex_ce.hex_3e.Thm_Nikodym_Scaffold_abs_prefixSumBelow_le
-- name    : Nikodym.Scaffold.abs_prefixSumBelow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:03.75198+00:00
-- url     : https://prove2.me/theorems/ce3e878c-7aee-41c1-a351-85b9fac6f0b9
-- title:
--   Scaffold: abs prefix Sum Below le
-- statement:
--   Blueprint T01c: the prefix sum below `i` is bounded by `ρ i D_{i+1}` on the digit space.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L359-L377
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L359-L377

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}

theorem Nikodym.Scaffold.abs_prefixSumBelow_le (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (prefixSumBelow n q k w i)| ≤ ρ * i.val * Params.D n q (i.val + 1) := by sorry
