-- Prove2me | Theorems.hex_87.hex_95.Thm_UpperTheory_Esk_LinearTraceLemmas_evl_apply
-- name    : UpperTheory.Esk.LinearTraceLemmas.evl_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:39.838641+00:00
-- url     : https://prove2.me/theorems/8795e729-1ae9-4a53-85ed-d1fb22307b51
-- title:
--   Linear Trace Lemmas: evl apply
-- statement:
--   The Linear Trace Lemmas construction uses the evl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfLinTr.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfLinTr.lean#L13-L13

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_4c.hex_d0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfLinTr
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.LinearTraceLemmas
variable {A Y : Type} [MeasurableSpace Y] (ν : Measure Y) (V : Submodule ℂ (A → ℂ))

theorem UpperTheory.Esk.LinearTraceLemmas.evl_apply (a : A) (f : V) : evl V a f = f.1 a := by sorry
