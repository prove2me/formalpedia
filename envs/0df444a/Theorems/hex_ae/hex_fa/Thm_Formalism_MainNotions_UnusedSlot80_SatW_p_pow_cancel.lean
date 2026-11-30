-- Prove2me | Theorems.hex_ae.hex_fa.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_pow_cancel
-- name    : Formalism.MainNotions.UnusedSlot80.SatW.p_pow_cancel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:50:52.29705+00:00
-- url     : https://prove2.me/theorems/aefa2a6e-2c57-5738-9da3-8b3432c35d87
-- title:
--   Sat W: p pow cancel
-- statement:
--   The Sat W construction uses the p pow cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L60-L68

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

theorem Formalism.MainNotions.UnusedSlot80.SatW.p_pow_cancel {p : ℕ} (hO : ∀ c : O, ((p : ℕ) : O) * c = 0 → c = 0) (k : ℕ) {a b : LetA O n}
    (h : ((p : ℕ) : LetA O n) ^ k * a = ((p : ℕ) : LetA O n) ^ k * b) : a = b := by sorry
