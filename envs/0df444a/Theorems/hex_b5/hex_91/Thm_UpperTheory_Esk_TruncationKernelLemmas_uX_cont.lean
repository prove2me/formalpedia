-- Prove2me | Theorems.hex_b5.hex_91.Thm_UpperTheory_Esk_TruncationKernelLemmas_uX_cont
-- name    : UpperTheory.Esk.TruncationKernelLemmas.uX_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:09.299616+00:00
-- url     : https://prove2.me/theorems/b591a1ad-7094-4cc5-951e-6bb812542228
-- title:
--   Truncation Kernel Lemmas: u X cont
-- statement:
--   The Truncation Kernel Lemmas construction uses the u X cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfEcut.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfEcut.lean#L54-L58

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_3e.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfEcut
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.TruncationKernelLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.TruncationKernelLemmas.uX_cont {I : Type} [Fintype I] (hkc : Continuous fun p : P × P => kap p.1 p.2) :
    Continuous (uX : X I → ℝ) := by sorry
