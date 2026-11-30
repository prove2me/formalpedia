-- Prove2me | Theorems.hex_cb.hex_1f.Thm_Formalism_MainNotions_UnusedSlot80_LevR_card_delF
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.card_delF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:33.264236+00:00
-- url     : https://prove2.me/theorems/cb1f0180-8b55-5239-89d6-1515a3646ecc
-- title:
--   Lev R: card del F
-- statement:
--   The Lev R construction uses the card del F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L699-L706
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L699-L706

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)

theorem Formalism.MainNotions.UnusedSlot80.LevR.card_delF (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l)
    (hA : CaseA K LL) : ((HW l).W K 1 LL hA.2.2).DelF.card = l - 1 := by sorry
