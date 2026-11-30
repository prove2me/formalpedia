-- Prove2me | Theorems.hex_c8.hex_f5.Thm_Formalism_MainNotions_UnusedSlot80_levETie_of
-- name    : Formalism.MainNotions.UnusedSlot80.levETie_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:35.481568+00:00
-- url     : https://prove2.me/theorems/c8f5d657-6195-5c13-919c-4c54c1c1f6f7
-- title:
--   Unused Slot80: lev ETie of
-- statement:
--   The Unused Slot80 construction uses the lev ETie of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelOneUniformizerCoeffVanish.lean#L501-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelOneUniformizerCoeffVanish.lean#L501-L507

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.UnusedSlot80.levETie_of (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h4 : Formalism.MainNotions.DeltaInvariantLattices.p4L D.loc HW D.locA F Cm) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) :
    LevE.Comparison₂ ((HW l).W K 1 LL hG) ((Cm l).C K 1 LL hG).tie.levB := by sorry
