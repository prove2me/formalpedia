-- Prove2me | Theorems.hex_ba.hex_95.Thm_GlobalTheory_T_sizes_PP_and_dim_and_TOv_le_x_rpow_Ct
-- name    : GlobalTheory.T.sizes_PP_and_dim_and_TOv_le_x_rpow_Ct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:45.462232+00:00
-- url     : https://prove2.me/theorems/ba95004e-696e-5535-a7fe-0c53705e062c
-- title:
--   T: sizes PP and dim and TOv le x rpow Ct
-- statement:
--   The T construction uses the sizes PP and dim and TOv le x rpow Ct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowPpDimToLeRpowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowPpDimToLeRpowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPpDimToLeRpow
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPpDimToLeRpowStatement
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

theorem GlobalTheory.T.sizes_PP_and_dim_and_TOv_le_x_rpow_Ct : SzRow (fun C D L => ((C.T.CP * zBase L ^ C.T.eP) ≤ L.sc.x ^ L.Ct) ∧ (((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) ≤ L.sc.x ^ L.Ct) ∧ (((TOv L.sc : ℕ) : ℝ) ≤ L.sc.x ^ L.Ct)) := by sorry
