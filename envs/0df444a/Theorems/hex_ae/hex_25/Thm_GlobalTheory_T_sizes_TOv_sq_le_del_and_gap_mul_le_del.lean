-- Prove2me | Theorems.hex_ae.hex_25.Thm_GlobalTheory_T_sizes_TOv_sq_le_del_and_gap_mul_le_del
-- name    : GlobalTheory.T.sizes_TOv_sq_le_del_and_gap_mul_le_del
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:48.268793+00:00
-- url     : https://prove2.me/theorems/ae258ae6-f267-5ede-a374-4363733762c0
-- title:
--   T: sizes TOv sq le del and gap mul le del
-- statement:
--   The T construction uses the sizes TOv sq le del and gap mul le del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowDelTOGapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowDelTOGapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fa.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowDelTOGap
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowDelTOGapStatement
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

theorem GlobalTheory.T.sizes_TOv_sq_le_del_and_gap_mul_le_del : SzRow (fun C D L => ((((TOv L.sc : ℕ) : ℝ)) ^ 2 ≤ ((D.s.Del : ℚ) : ℝ)) ∧ ((((TOv L.sc : ℕ) : ℝ) + (D.R.f * D.R.r.choose 2 : ℕ) + 2) * (((TOv L.sc : ℕ) : ℝ) + (D.R.f * D.R.r.choose 2 : ℕ) + 2 + 2 * (D.R.N D.R.m : ℝ)) ≤ ((D.s.Del : ℚ) : ℝ))) := by sorry
