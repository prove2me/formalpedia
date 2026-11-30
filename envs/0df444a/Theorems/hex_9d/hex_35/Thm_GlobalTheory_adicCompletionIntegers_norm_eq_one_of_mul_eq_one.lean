-- Prove2me | Theorems.hex_9d.hex_35.Thm_GlobalTheory_adicCompletionIntegers_norm_eq_one_of_mul_eq_one
-- name    : GlobalTheory.adicCompletionIntegers_norm_eq_one_of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:31:58.794447+00:00
-- url     : https://prove2.me/theorems/9d356338-8733-5ba0-bb3f-505d8109dc9e
-- title:
--   Global Theory: adic Completion Integers norm eq one of mul eq one
-- statement:
--   The Global Theory construction uses the adic Completion Integers norm eq one of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdicCompletionIntegersNormEqOneOfMulEqOne.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdicCompletionIntegersNormEqOneOfMulEqOne.lean#L9-L20

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_be.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdicCompletionIntegersNormEqOneOfMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
open GlobalTheory

theorem GlobalTheory.adicCompletionIntegers_norm_eq_one_of_mul_eq_one (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : v.adicCompletionIntegers F) (h : x * y = 1) : ‖(x : Fv F v)‖ = 1 := by sorry
