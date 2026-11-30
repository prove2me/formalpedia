-- Prove2me | Theorems.hex_6a.hex_03.Thm_GlobalTheory_T_sizes_rank_and_poly_counts_le_TOv
-- name    : GlobalTheory.T.sizes_rank_and_poly_counts_le_TOv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:51:36.623827+00:00
-- url     : https://prove2.me/theorems/6a0370b0-b4a3-5188-9795-54f6132740cf
-- title:
--   T: sizes rank and poly counts le TOv
-- statement:
--   The T construction uses the sizes rank and poly counts le TOv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowRankPolysLeTOStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowRankPolysLeTOStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankPolysLeTO
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_ac.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankPolysLeTOStatement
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

theorem GlobalTheory.T.sizes_rank_and_poly_counts_le_TOv : SzRow (fun C D L => (((D.R.f * D.R.r.choose 2 : ℕ) + 2) * (nWv D.R L.sc : ℕ) + 2 * D.R.r ≤ (TOv L.sc : ℕ)) ∧ (40 * ((D.R.f * D.R.r.choose 2 : ℕ) + 2) ≤ (TOv L.sc : ℕ)) ∧ (11 * (D.R.f * D.R.r.choose 2 : ℕ) ^ 2 ≤ (TOv L.sc : ℕ)) ∧ (D.R.r + 2 * (2 * 5 ^ 4 * D.R.r) * ((D.R.f * D.R.r.choose 2 : ℕ) + 1) ≤ (TOv L.sc : ℕ))) := by sorry
