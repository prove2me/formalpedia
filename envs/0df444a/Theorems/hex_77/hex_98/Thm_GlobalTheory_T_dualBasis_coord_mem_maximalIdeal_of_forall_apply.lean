-- Prove2me | Theorems.hex_77.hex_98.Thm_GlobalTheory_T_dualBasis_coord_mem_maximalIdeal_of_forall_apply
-- name    : GlobalTheory.T.dualBasis_coord_mem_maximalIdeal_of_forall_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:09.106495+00:00
-- url     : https://prove2.me/theorems/779830b1-de18-5a14-aaf3-a80625685393
-- title:
--   T: dual Basis coord mem maximal Ideal of forall apply
-- statement:
--   The T construction uses the dual Basis coord mem maximal Ideal of forall apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualBasisCoordMemMaximalIdealOfForallApplyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualBasisCoordMemMaximalIdealOfForallApplyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApply
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApplyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dualBasis_coord_mem_maximalIdeal_of_forall_apply : ∀ (O : Type) [CommRing O] [IsLocalRing O] (M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Projective O M] (k : ℕ) (lb : Module.Basis (Fin k) O (Module.Dual O M)) (l : Module.Dual O M), (∀ w, l w ∈ IsLocalRing.maximalIdeal O) → ∀ j, lb.repr l j ∈ IsLocalRing.maximalIdeal O := by sorry
