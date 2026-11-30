-- Prove2me | Theorems.hex_61.hex_ff.Thm_UpperTheory_Esk_KappaIntegralLemmas_meas_abs_im
-- name    : UpperTheory.Esk.KappaIntegralLemmas.meas_abs_im
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:06:17.065631+00:00
-- url     : https://prove2.me/theorems/61ffc7b0-c9a2-4749-a618-09bb7120107c
-- title:
--   Kappa Integral Lemmas: meas abs im
-- statement:
--   The Kappa Integral Lemmas construction uses the meas abs im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfKapInt.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfKapInt.lean#L61-L62

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_3c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfKapInt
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
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KappaIntegralLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.KappaIntegralLemmas.meas_abs_im : Measurable fun x : P => |x.1.im| := by sorry
