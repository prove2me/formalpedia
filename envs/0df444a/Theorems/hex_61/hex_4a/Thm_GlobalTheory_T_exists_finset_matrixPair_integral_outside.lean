-- Prove2me | Theorems.hex_61.hex_4a.Thm_GlobalTheory_T_exists_finset_matrixPair_integral_outside
-- name    : GlobalTheory.T.exists_finset_matrixPair_integral_outside
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:32:44.073325+00:00
-- url     : https://prove2.me/theorems/614a71fc-1530-5025-a0d5-6081e769f392
-- title:
--   T: exists finset matrix Pair integral outside
-- statement:
--   The T construction uses the exists finset matrix Pair integral outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFinsetMatrixPairIntegralOutsideStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFinsetMatrixPairIntegralOutsideStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetMatrixPairIntegralOutside
import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_89.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetMatrixPairIntegralOutsideStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finset_matrixPair_integral_outside : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (M N : Matrix κ κ (Af F)), ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ i j, evalV F v (M i j) ∈ v.adicCompletionIntegers F ∧ evalV F v (N i j) ∈ v.adicCompletionIntegers F := by sorry
