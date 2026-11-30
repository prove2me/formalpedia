-- Prove2me | Theorems.hex_63.hex_b7.Thm_PositivityTheory_Xgp_W_exists_step_of_lt
-- name    : PositivityTheory.Xgp.W.exists_step_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:10.995168+00:00
-- url     : https://prove2.me/theorems/63b72fe0-e38c-5e99-ab52-897befdb0f88
-- title:
--   W: exists step of lt
-- statement:
--   The W construction uses the exists step of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L178-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L178-L197

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}

theorem PositivityTheory.Xgp.W.exists_step_of_lt (hj : j ≤ N) {r c : Fin N} (h : c < r) (hs : ((r : ℕ) < N - j ↔ (c : ℕ) < N - j)) :
    ∃ i, IsProperStep N j i ∧ c ∈ stepCols N j i ∧ ∀ a ∈ stepCols N j i, a ≤ c := by sorry
