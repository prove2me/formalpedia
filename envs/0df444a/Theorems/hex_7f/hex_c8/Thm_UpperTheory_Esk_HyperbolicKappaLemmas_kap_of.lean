-- Prove2me | Theorems.hex_7f.hex_c8.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_kap_of
-- name    : UpperTheory.Esk.HyperbolicKappaLemmas.kap_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:10:25.4191+00:00
-- url     : https://prove2.me/theorems/7fc8524e-970c-4259-9fbc-bea34f33e393
-- title:
--   Hyperbolic Kappa Lemmas: kap of
-- statement:
--   The Hyperbolic Kappa Lemmas construction uses the kap of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicKappaPropertiesProof.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicKappaPropertiesProof.lean#L21-L24

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_75.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicKappaPropertiesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicKappaLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.HyperbolicKappaLemmas.kap_of {z w : P} (h : 0 < z.1.im * w.1.im) :
    kap z w = 4 * (z.1.im * w.1.im) / ‖z.1 - conj w.1‖ ^ 2 := by sorry
