-- Prove2me | Theorems.hex_8e.hex_53.Thm_UpperTheory_Esk_KappaIntegralLemmas_har1
-- name    : UpperTheory.Esk.KappaIntegralLemmas.har1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:04:24.875528+00:00
-- url     : https://prove2.me/theorems/8e537922-b902-53a0-b12c-477a79a47df9
-- title:
--   Kappa Integral Lemmas: har1
-- statement:
--   The Kappa Integral Lemmas construction uses the har1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfKapInt.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfKapInt.lean#L33-L42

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

theorem UpperTheory.Esk.KappaIntegralLemmas.har1 (hB : B1c) (z w w' : P) (h : 1 / 2 ≤ kap w w') (e : ℝ) (he : 0 ≤ e) :
    kap z w ^ e ≤ (8 : ℝ) ^ e * kap z w' ^ e := by sorry
