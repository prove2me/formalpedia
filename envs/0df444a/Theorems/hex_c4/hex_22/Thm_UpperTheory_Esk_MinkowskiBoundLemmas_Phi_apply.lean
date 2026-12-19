-- Prove2me | Theorems.hex_c4.hex_22.Thm_UpperTheory_Esk_MinkowskiBoundLemmas_Phi_apply
-- name    : UpperTheory.Esk.MinkowskiBoundLemmas.Phi_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:18:47.535427+00:00
-- url     : https://prove2.me/theorems/c422efa1-2305-5e48-801f-bc5d02d91951
-- title:
--   Minkowski Bound Lemmas: Phi apply
-- statement:
--   The Minkowski Bound Lemmas construction uses the Phi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMinkP.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMinkP.lean#L32-L33

import Mathlib
import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_e9.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMinkP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Module Finset
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MinkowskiBoundLemmas
open scoped Classical

theorem UpperTheory.Esk.MinkowskiBoundLemmas.Phi_apply (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (y : Ix F ⊕ Ix F → ℝ) :
    Phi F y = (B F (fun i => y (Sum.inl i)), B F (fun i => y (Sum.inr i))) := by sorry
