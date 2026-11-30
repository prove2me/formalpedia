-- Prove2me | Theorems.hex_c9.hex_0b.Thm_LateralTheory_KummerTheory_ev_add
-- name    : LateralTheory.KummerTheory.ev_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:18.873313+00:00
-- url     : https://prove2.me/theorems/c90bc56d-e416-55e6-b8de-2dc54a88438c
-- title:
--   Kummer Theory: ev add
-- statement:
--   The Kummer Theory construction uses the ev add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictPfEv.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictPfEv.lean#L8-L10

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.ev_add (R : Type) [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n) p s h U x :
    ev (α + β) p s h U x = ev α p s h U x + ev β p s h U x := by sorry
