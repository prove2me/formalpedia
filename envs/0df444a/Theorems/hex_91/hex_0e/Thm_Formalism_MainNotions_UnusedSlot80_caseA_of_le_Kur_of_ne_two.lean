-- Prove2me | Theorems.hex_91.hex_0e.Thm_Formalism_MainNotions_UnusedSlot80_caseA_of_le_Kur_of_ne_two
-- name    : Formalism.MainNotions.UnusedSlot80.caseA_of_le_Kur_of_ne_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:03:34.072998+00:00
-- url     : https://prove2.me/theorems/910ea4de-ce5e-47f1-99a9-ab9670f1e81a
-- title:
--   Unused Slot80: case A of le Kur of ne two
-- statement:
--   The Unused Slot80 construction uses the case A of le Kur of ne two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusIterateUniformizerUnitProducts.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusIterateUniformizerUnitProducts.lean#L107-L111

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.caseA_of_le_Kur_of_ne_two {l : ℕ} [Fact l.Prime] (P : LocPrime l) (H : LocHW l P) {K LL : FinExt l} (h : Good K 1 LL)
    (hK : K.1 ≤ MaximalUnramifiedExtension l) (hl : l ≠ 2) : Formalism.MainNotions.LiftingTheory.CaseA (H.W K 1 LL h) := by sorry
