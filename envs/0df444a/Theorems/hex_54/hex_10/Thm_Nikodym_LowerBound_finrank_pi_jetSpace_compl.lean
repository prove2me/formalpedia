-- Prove2me | Theorems.hex_54.hex_10.Thm_Nikodym_LowerBound_finrank_pi_jetSpace_compl
-- name    : Nikodym.LowerBound.finrank_pi_jetSpace_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:42.964518+00:00
-- url     : https://prove2.me/theorems/5410a6ef-0a69-5d64-af17-b6ba059cc300
-- title:
--   Lower Bound: finrank pi jet Space compl
-- statement:
--   Blueprint G04: the dimension of the product of the jet spaces at the grid points outside `B₀`
--   is the sum of the corresponding jet dimensions.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L70-L74
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L70-L74

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]

theorem Nikodym.LowerBound.finrank_pi_jetSpace_compl :
    Module.finrank K (∀ x : {x : Fin d → F // x ∉ B₀}, JetSpace I (liftPt x.1) r) =
      ∑ x ∈ B₀ᶜ, jetDim I (liftPt x) r := by sorry
