-- Prove2me | Theorems.hex_ad.hex_e2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_exists_pos_const_Lagrange_condition
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.exists_pos_const_Lagrange_condition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:11.342626+00:00
-- url     : https://prove2.me/theorems/ade2ac98-b0b3-59b1-b6b0-6b26b65f24ac
-- title:
--   Crystalline Lifting Inputs: exists pos const Lagrange condition
-- statement:
--   The Crystalline Lifting Inputs construction uses the exists pos const Lagrange condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L327-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L327-L327

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_44.hex_15.Thm_Formalism_MainNotions_RamifiedCoefficientChains_exists_pos_const_Lagrange_condition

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

theorem Formalism.MainNotions.CrystallineLiftingInputs.exists_pos_const_Lagrange_condition (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : adm5 D HW F := by sorry
