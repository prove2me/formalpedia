-- Prove2me | Theorems.hex_d1.hex_65.Thm_UpperTheory_Esk_UnipotentIntegrandLemmas_measurable_Lg
-- name    : UpperTheory.Esk.UnipotentIntegrandLemmas.measurable_Lg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:43.629438+00:00
-- url     : https://prove2.me/theorems/d165cb8a-a154-5c5d-b43d-69b484efab78
-- title:
--   Unipotent Integrand Lemmas: measurable Lg
-- statement:
--   The Unipotent Integrand Lemmas construction uses the measurable Lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UnipotentIntegrandVanishesProof.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UnipotentIntegrandVanishesProof.lean#L15-L18

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7c.hex_3f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SigmaFiniteInverseAbsDensity
import Definitions.hex_d0.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HaarIcc
import Definitions.hex_f5.hex_0b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IntegralProdLog
import Definitions.hex_2d.hex_5d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentIntegrandVanishesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentIntegrandLemmas

theorem UpperTheory.Esk.UnipotentIntegrandLemmas.measurable_Lg {I : Type} [Fintype I] : Measurable (large₂ (I := I)) := by sorry
