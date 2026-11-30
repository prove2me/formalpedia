-- Prove2me | Theorems.hex_8e.hex_f0.Thm_GlobalTheory_T_sizes_sizeLa_sizeRho_sizeBot
-- name    : GlobalTheory.T.sizes_sizeLa_sizeRho_sizeBot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:53.065701+00:00
-- url     : https://prove2.me/theorems/8ef0fbe7-6b2d-5f80-b24f-528b218d9e14
-- title:
--   T: sizes size La size Rho size Bot
-- statement:
--   The T construction uses the sizes size La size Rho size Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowLaRhoBotStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowLaRhoBotStatement.lean#L7-L8

import Mathlib
import Definitions.hex_06.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLaRhoBot
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLaRhoBotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sizes_sizeLa_sizeRho_sizeBot : SzRow (fun _ _ L => SizeLa L ∧ SizeRho L ∧ SizeBot L) := by sorry
