-- Prove2me | Theorems.hex_6a.hex_49.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_cancel
-- name    : Formalism.MainNotions.UnusedSlot80.SatW.p_cancel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:40:26.128708+00:00
-- url     : https://prove2.me/theorems/6a49fdfa-29a6-4da5-b95d-6e24b8e7f976
-- title:
--   Sat W: p cancel
-- statement:
--   The Sat W construction uses the p cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L46-L58

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] {n : ℕ}

theorem Formalism.MainNotions.UnusedSlot80.SatW.p_cancel {p : ℕ} (hO : ∀ c : O, ((p : ℕ) : O) * c = 0 → c = 0) {a b : LetA O n}
    (h : ((p : ℕ) : LetA O n) * a = ((p : ℕ) : LetA O n) * b) : a = b := by sorry
