-- Prove2me | Theorems.hex_71.hex_94.Thm_GlobalTheory_Diag_PG_data_of_rows
-- name    : GlobalTheory.Diag.PG.data_of_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:51:04.952132+00:00
-- url     : https://prove2.me/theorems/719466dc-8764-5ad0-afc0-e43788784f83
-- title:
--   PG: data of rows
-- statement:
--   The PG construction uses the data of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DataConditionsOfGlobalAndRealRows.lean#L12-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DataConditionsOfGlobalAndRealRows.lean#L12-L178

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_f1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsSizeComparisonsStatement
import Definitions.hex_5d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DataConditionsOfGlobalAndRealRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S

theorem GlobalTheory.Diag.PG.data_of_rows (eps CD : ℝ) (he : 0 < eps) (he' : eps < 1 / 52) (hCD : 3 ≤ CD) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (D : D7) (Cg C0 : ℝ), Glob0 D x eps CD Cg → Nodes D x eps → ArithmeticConditionsOfDatum D →
      DuWin D C0 → StandingNumericalData D C0 := by sorry
