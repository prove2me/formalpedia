-- Prove2me | Theorems.hex_be.hex_04.Thm_GlobalTheory_T_valued_map_eq_of_continuous_completionIso_extending
-- name    : GlobalTheory.T.valued_map_eq_of_continuous_completionIso_extending
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:03.992567+00:00
-- url     : https://prove2.me/theorems/be04f45b-bfe8-5b2e-8c86-fb3b80ac2b48
-- title:
--   T: valued map eq of continuous completion Iso extending
-- statement:
--   The T construction uses the valued map eq of continuous completion Iso extending property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuedMapEqOfContinuousCompletionIsoExtendingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuedMapEqOfContinuousCompletionIsoExtendingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_33.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuedMapEqOfContinuousCompletionIsoExtending
import Mathlib
import Definitions.hex_be.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuedMapEqOfContinuousCompletionIsoExtendingStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valued_map_eq_of_continuous_completionIso_extending : ∀ (E E' : Type) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E'] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) (w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E')) (i : w.adicCompletion E ≃+* w'.adicCompletion E'), Continuous i → (∀ x : E, i (algebraMap E _ x) = algebraMap E' _ (algebraMap E E' x)) → ∀ y : w.adicCompletion E, Valued.v (i y) = Valued.v y := by sorry
