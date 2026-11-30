-- Prove2me | Theorems.hex_6a.hex_2c.Thm_GlobalTheory_CuspRep_cornerGL_apply_ne_loctri
-- name    : GlobalTheory.CuspRep.cornerGL_apply_ne_loctri
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:46:24.710949+00:00
-- url     : https://prove2.me/theorems/6a2c5f3c-df47-574f-9218-f4efda069d84
-- title:
--   Cusp Rep: corner GL apply ne loctri
-- statement:
--   The Cusp Rep construction uses the corner GL apply ne loctri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalUpperUnipotentAdelicUpperUnipotent.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalUpperUnipotentAdelicUpperUnipotent.lean#L11-L15

import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalUpperUnipotentAdelicUpperUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspRep

theorem GlobalTheory.CuspRep.cornerGL_apply_ne_loctri {R S : Type} [CommRing R] [CommRing S] {a : ℕ} (s : R →ₙ+* S)
    (g : GL (Fin a) R) {i j : Fin a} (h : i ≠ j) :
    (cornerGL a s g).val i j = s (g.val i j) := by sorry
