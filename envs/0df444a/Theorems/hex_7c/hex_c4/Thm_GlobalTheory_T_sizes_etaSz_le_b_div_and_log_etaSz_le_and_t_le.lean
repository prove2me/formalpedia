-- Prove2me | Theorems.hex_7c.hex_c4.Thm_GlobalTheory_T_sizes_etaSz_le_b_div_and_log_etaSz_le_and_t_le
-- name    : GlobalTheory.T.sizes_etaSz_le_b_div_and_log_etaSz_le_and_t_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:51:25.065133+00:00
-- url     : https://prove2.me/theorems/7cc4c615-c463-5139-9d66-b8d09ddd9da9
-- title:
--   T: sizes eta Sz le b div and log eta Sz le and t le
-- statement:
--   The T construction uses the sizes eta Sz le b div and log eta Sz le and t le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowEtaBoundsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowEtaBoundsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_03.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaBounds
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_09.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaBoundsStatement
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

theorem GlobalTheory.T.sizes_etaSz_le_b_div_and_log_etaSz_le_and_t_le : SzRow (fun C D L => (L.etaSz ≤ L.sc.b / ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3)) ∧ (Real.log L.etaSz ≤ L.sc.x ^ (L.sc.eps / 4)) ∧ ((D.R.t : ℝ) ≤ L.etaSz) ∧ ((D.R.t : ℝ) * L.etaSz ≤ L.sc.w'' D.R.n / L.sc.x) ∧ ((D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * L.etaSz ≤ L.sc.w'' D.R.n)) := by sorry
