-- Prove2me | Theorems.hex_cb.hex_fb.Thm_Formalism_MainNotions_UnusedSlot80_universal_general_of_level_inverse
-- name    : Formalism.MainNotions.UnusedSlot80.universal_general_of_level_inverse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:33.395602+00:00
-- url     : https://prove2.me/theorems/cbfb1e6e-e652-5c7f-ac12-9828de206664
-- title:
--   Unused Slot80: universal general of level inverse
-- statement:
--   The Unused Slot80 construction uses the universal general of level inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfLevelInverse.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfLevelInverse.lean#L33-L38

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneratorsOfUnits
import Definitions.hex_58.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfInverseLevels
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c1.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfLevelInverse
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.UnusedSlot80.universal_general_of_level_inverse (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (h15 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D)
    (hInv : AtCaseA fun l _ K LL hG => Formalism.MainNotions.UnusedSlot80.CutU.InvLevCore ((HW l).W K 1 LL hG)) :
    UniversalComponentCaseA D HW F Cm := by sorry
