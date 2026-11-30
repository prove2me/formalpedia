-- Prove2me | Theorems.hex_72.hex_6e.Thm_GlobalTheory_LogCris_Thick_i_mem
-- name    : GlobalTheory.LogCris.Thick.i_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:12.474898+00:00
-- url     : https://prove2.me/theorems/726e8579-1e47-4714-8805-e246cc62ba38
-- title:
--   Thick: i mem
-- statement:
--   The Thick construction uses the i mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L173-L174

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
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
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Thick
variable {L}

theorem GlobalTheory.LogCris.Thick.i_mem (T : Thick L) {x : b.R} (hx : x ∈ b.I) : T.i x ∈ T.J := by sorry
