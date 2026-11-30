-- Prove2me | Theorems.hex_9e.hex_58.Thm_GlobalTheory_RootClassCount_isIntegral_herm_iff
-- name    : GlobalTheory.RootClassCount.isIntegral_herm_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:14:30.722662+00:00
-- url     : https://prove2.me/theorems/9e58d6e6-268a-570c-9f7f-69152aea3613
-- title:
--   Root Class Count: is Integral herm iff
-- statement:
--   The Root Class Count construction uses the is Integral herm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetSelfDualClassesRootDiscr.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetSelfDualClassesRootDiscr.lean#L16-L19

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClassesSelfDualOfSelfDual
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Definitions.hex_84.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSelfDualClassesRootDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Submodule
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg rdE)
open GlobalTheory
open GlobalTheory.RootClassCount
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.RootClassCount.isIntegral_herm_iff {n : ℕ} (x y : Fin n → E) :
    IsIntegral ℤ (herm 1 y x) ↔ IsIntegral ℤ (∑ i, IsCMField.complexConj E (x i) * y i) := by sorry
