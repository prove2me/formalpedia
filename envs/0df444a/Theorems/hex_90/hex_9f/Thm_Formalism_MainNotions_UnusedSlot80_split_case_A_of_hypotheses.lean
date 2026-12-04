-- Prove2me | Theorems.hex_90.hex_9f.Thm_Formalism_MainNotions_UnusedSlot80_split_case_A_of_hypotheses
-- name    : Formalism.MainNotions.UnusedSlot80.split_case_A_of_hypotheses
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:24.463297+00:00
-- url     : https://prove2.me/theorems/909fb5e8-3005-5757-8073-15613e9860df
-- title:
--   Unused Slot80: split case A of hypotheses
-- statement:
--   The Unused Slot80 construction uses the split case A of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrobeniusLevels.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrobeniusLevels.lean#L21-L28

import Definitions.hex_43.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPrimOfGood
import Definitions.hex_7c.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitShapeLRec
import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfPolarShape
import Definitions.hex_95.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrobeniusLevels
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

theorem Formalism.MainNotions.UnusedSlot80.split_case_A_of_hypotheses (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmSplitA D HW F Cm) (hArc : AdmArcA D HW F Cm)
    (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm) (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hTr : Formalism.MainNotions.LiftingTheory.ExistsUnitClasses D HW F) (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F)
    (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F) (h23 : Formalism.MainNotions.LiftingTheory.adm23 D HW F) (h17 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D)
    (h2 : LevelZeroModPRefinedLocal D HW) : SplittingArcLifting D HW F Cm := by sorry
