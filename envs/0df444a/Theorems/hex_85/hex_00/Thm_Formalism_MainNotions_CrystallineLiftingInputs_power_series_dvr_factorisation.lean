-- Prove2me | Theorems.hex_85.hex_00.Thm_Formalism_MainNotions_CrystallineLiftingInputs_power_series_dvr_factorisation
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.power_series_dvr_factorisation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:24:20.324736+00:00
-- url     : https://prove2.me/theorems/850054e0-e933-4bc5-a835-d4fd177e6abb
-- title:
--   Crystalline Lifting Inputs: power series dvr factorisation
-- statement:
--   The Crystalline Lifting Inputs construction uses the power series dvr factorisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L13-L15

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions

theorem Formalism.MainNotions.CrystallineLiftingInputs.power_series_dvr_factorisation : PowerSeriesDVRFactorisation := by sorry
