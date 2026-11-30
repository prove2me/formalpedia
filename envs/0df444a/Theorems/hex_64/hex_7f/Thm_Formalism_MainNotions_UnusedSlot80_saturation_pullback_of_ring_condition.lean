-- Prove2me | Theorems.hex_64.hex_7f.Thm_Formalism_MainNotions_UnusedSlot80_saturation_pullback_of_ring_condition
-- name    : Formalism.MainNotions.UnusedSlot80.saturation_pullback_of_ring_condition
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:06:28.423056+00:00
-- url     : https://prove2.me/theorems/647fa5ad-0c3a-4bbc-90f7-68aeaa853343
-- title:
--   Unused Slot80: saturation pullback of ring condition
-- statement:
--   The Unused Slot80 construction uses the saturation pullback of ring condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L262-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L262-L266

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.saturation_pullback_of_ring_condition (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) : Formalism.MainNotions.ArcLiftingSetup.SaturationFrobeniusPullback D HW F := by sorry
