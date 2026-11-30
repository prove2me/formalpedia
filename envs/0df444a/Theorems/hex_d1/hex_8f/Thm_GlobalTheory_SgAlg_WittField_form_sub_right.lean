-- Prove2me | Theorems.hex_d1.hex_8f.Thm_GlobalTheory_SgAlg_WittField_form_sub_right
-- name    : GlobalTheory.SgAlg.WittField.form_sub_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:10:24.042183+00:00
-- url     : https://prove2.me/theorems/d18f5ade-2125-41a8-a484-b7f21506db08
-- title:
--   Witt Field: form sub right
-- statement:
--   The Witt Field construction uses the form sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WittExtensionHermitianFrames.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WittExtensionHermitianFrames.lean#L19-L21

import Mathlib
import Definitions.hex_2f.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InFrameStabilizer
import Definitions.hex_9d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExtensionHermitianFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.SgAlg GlobalTheory.SgAlg.WittField
variable {E : Type} [Field E] {σ : E →+* E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.SgAlg.WittField.form_sub_right (v w w' : Fin n → E) : form σ J v (w - w') = form σ J v w - form σ J v w' := by sorry
