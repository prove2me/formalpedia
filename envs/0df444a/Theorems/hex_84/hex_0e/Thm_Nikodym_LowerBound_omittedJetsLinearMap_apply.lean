-- Prove2me | Theorems.hex_84.hex_0e.Thm_Nikodym_LowerBound_omittedJetsLinearMap_apply
-- name    : Nikodym.LowerBound.omittedJetsLinearMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:29.96873+00:00
-- url     : https://prove2.me/theorems/840ee889-d0d7-4d00-b50e-0ebfb0cf9783
-- title:
--   Lower Bound: omitted Jets Linear Map apply
-- statement:
--   Blueprint G04: the components of `omittedJetsLinearMap`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L61-L64
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L61-L64

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
omit [Fintype F]

theorem Nikodym.LowerBound.omittedJetsLinearMap_apply (v : restrictionSpace I T) (x : {x : Fin d → F // x ∉ B₀}) :
    omittedJetsLinearMap I r B₀ T v x =
      gridJetsLinearMap I r (v : MvPolynomial (Fin d) K ⧸ I) x.1 := by sorry

attribute [defeq] Nikodym.LowerBound.omittedJetsLinearMap_apply
