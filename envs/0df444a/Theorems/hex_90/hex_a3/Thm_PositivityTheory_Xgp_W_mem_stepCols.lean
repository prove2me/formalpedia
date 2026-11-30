-- Prove2me | Theorems.hex_90.hex_a3.Thm_PositivityTheory_Xgp_W_mem_stepCols
-- name    : PositivityTheory.Xgp.W.mem_stepCols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:56:54.184104+00:00
-- url     : https://prove2.me/theorems/90a34490-0b46-586a-8708-731beea0b443
-- title:
--   W: mem step Cols
-- statement:
--   The W construction uses the mem step Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L21-L24

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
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

theorem PositivityTheory.Xgp.W.mem_stepCols {i c : Fin N} : c ∈ stepCols N j i ↔
    ((i : ℕ) + 1 ≤ j ∧ N - j ≤ (c : ℕ) ∧ (c : ℕ) < N - j + ((i : ℕ) + 1)) ∨ (j < (i : ℕ) + 1 ∧ (c : ℕ) < (i : ℕ) + 1 - j) := by sorry
