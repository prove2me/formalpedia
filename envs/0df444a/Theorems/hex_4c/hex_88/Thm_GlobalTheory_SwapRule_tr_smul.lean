-- Prove2me | Theorems.hex_4c.hex_88.Thm_GlobalTheory_SwapRule_tr_smul
-- name    : GlobalTheory.SwapRule.tr_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:54:06.503297+00:00
-- url     : https://prove2.me/theorems/4c88ae68-2674-5dac-a9c5-8f97784c8b44
-- title:
--   Swap Rule: tr smul
-- statement:
--   The Swap Rule construction uses the tr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaRuleExchangePairMembers.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaRuleExchangePairMembers.lean#L57-L59

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}
variable {V1 V2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]

theorem GlobalTheory.SwapRule.tr_smul (c : ℂ) (f : FP r s p q →ₗ[ℂ] V2 ⊗[ℂ] V1) : tr (c • f) = c • tr f := by sorry
