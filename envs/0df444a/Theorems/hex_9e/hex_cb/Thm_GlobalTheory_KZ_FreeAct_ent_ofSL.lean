-- Prove2me | Theorems.hex_9e.hex_cb.Thm_GlobalTheory_KZ_FreeAct_ent_ofSL
-- name    : GlobalTheory.KZ.FreeAct.ent_ofSL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:57.586638+00:00
-- url     : https://prove2.me/theorems/9ecb93df-b7d0-44fb-bfbd-1cc9a848f03d
-- title:
--   Free Act: ent of SL
-- statement:
--   The Free Act construction uses the ent of SL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1CapGamma0LevelActsFreelyUpperHalfPlane.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1CapGamma0LevelActsFreelyUpperHalfPlane.lean#L9-L11

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_d7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1CapGamma0LevelActsFreelyUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FreeAct

theorem GlobalTheory.KZ.FreeAct.ent_ofSL (γ : SL(2, ℤ)) (i j : Fin 2) :
    ent (ofSL γ) i j = ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) := by sorry
