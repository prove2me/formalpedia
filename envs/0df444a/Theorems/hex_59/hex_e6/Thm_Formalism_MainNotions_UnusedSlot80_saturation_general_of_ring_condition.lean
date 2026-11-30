-- Prove2me | Theorems.hex_59.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_saturation_general_of_ring_condition
-- name    : Formalism.MainNotions.UnusedSlot80.saturation_general_of_ring_condition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:56.162152+00:00
-- url     : https://prove2.me/theorems/59e617e1-2ba9-5547-89bb-4cbd1b157e5f
-- title:
--   Unused Slot80: saturation general of ring condition
-- statement:
--   The Unused Slot80 construction uses the saturation general of ring condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L328-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L328-L331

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.saturation_general_of_ring_condition (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) : SaturationArcLifting D HW F := by sorry
