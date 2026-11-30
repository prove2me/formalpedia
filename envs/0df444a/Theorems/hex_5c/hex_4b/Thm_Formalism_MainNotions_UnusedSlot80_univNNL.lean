-- Prove2me | Theorems.hex_5c.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_univNNL
-- name    : Formalism.MainNotions.UnusedSlot80.univNNL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:17:24.020158+00:00
-- url     : https://prove2.me/theorems/5c4bd402-a36b-51b7-a503-74a1563e9dbc
-- title:
--   Unused Slot80: univ NNL
-- statement:
--   The Unused Slot80 construction uses the univ NNL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L791-L793
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L791-L793

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.UnivC

theorem Formalism.MainNotions.UnusedSlot80.univNNL (D : D7) (HW : HWOf D.loc) : AtCaseA fun l _ K LL hG =>
    UnivNNCore ((HW l).W K 1 LL hG) := by sorry
