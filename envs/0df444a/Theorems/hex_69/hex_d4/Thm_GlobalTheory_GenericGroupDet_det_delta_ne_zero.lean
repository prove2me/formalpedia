-- Prove2me | Theorems.hex_69.hex_d4.Thm_GlobalTheory_GenericGroupDet_det_delta_ne_zero
-- name    : GlobalTheory.GenericGroupDet.det_delta_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:51:19.689489+00:00
-- url     : https://prove2.me/theorems/69d4c699-821a-55f1-9220-5292fe1292c5
-- title:
--   Generic Group Det: det delta ne zero
-- statement:
--   The Generic Group Det construction uses the det delta ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorGroupDeterminantsNeZero.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorGroupDeterminantsNeZero.lean#L10-L17

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_64.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorGroupDeterminantsNeZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericGroupDet

theorem GlobalTheory.GenericGroupDet.det_delta_ne_zero (S : Type) [Group S] [Fintype S] [DecidableEq S] (f : S → ℂ)
    (hf : ∀ h, f h = if h = 1 then 1 else 0) :
    (Matrix.of fun h g : S => f (h * g)).det ≠ 0 := by sorry
