-- Prove2me | Theorems.hex_99.hex_60.Thm_GlobalTheory_T_sizes_t_add_cube_le_h0_and_f_mul_N_pow_le_h0
-- name    : GlobalTheory.T.sizes_t_add_cube_le_h0_and_f_mul_N_pow_le_h0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:49.873771+00:00
-- url     : https://prove2.me/theorems/9960f895-55f2-56b0-9fa0-fe752b8f2f04
-- title:
--   T: sizes t add cube le h0 and f mul N pow le h0
-- statement:
--   The T construction uses the sizes t add cube le h0 and f mul N pow le h0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowGapFunFNStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowGapFunFNStatement.lean#L7-L8

import Mathlib
import Definitions.hex_40.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowGapFunFN
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_bd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowGapFunFNStatement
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

theorem GlobalTheory.T.sizes_t_add_cube_le_h0_and_f_mul_N_pow_le_h0 : SzRow (fun C D L => ((D.R.t : ℝ) + 2 * ((D.R.k : ℝ) + D.R.m * (D.R.t + (D.R.r + 6) + 1)) ^ 3 + 1 ≤ h0 L) ∧ ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ C.P.Ch0N ≤ h0 L)) := by sorry
