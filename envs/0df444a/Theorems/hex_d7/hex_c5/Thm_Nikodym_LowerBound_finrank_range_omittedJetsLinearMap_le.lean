-- Prove2me | Theorems.hex_d7.hex_c5.Thm_Nikodym_LowerBound_finrank_range_omittedJetsLinearMap_le
-- name    : Nikodym.LowerBound.finrank_range_omittedJetsLinearMap_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:39.490365+00:00
-- url     : https://prove2.me/theorems/d7c59f0a-e045-495a-992f-377de2e29cd2
-- title:
--   Lower Bound: finrank range omitted Jets Linear Map le
-- statement:
--   Blueprint G04: the rank of `omittedJetsLinearMap` is at most the number of omitted-complement
--   jet conditions `∑_{x ∉ B₀} j_{I, ι x}(r)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L84-L88
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L84-L88

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]

theorem Nikodym.LowerBound.finrank_range_omittedJetsLinearMap_le :
    Module.finrank K (LinearMap.range (omittedJetsLinearMap I r B₀ T)) ≤
      ∑ x ∈ B₀ᶜ, jetDim I (liftPt x) r := by sorry
