-- Prove2me | Theorems.hex_c8.hex_cc.Thm_PositivityTheory_Xgp_W_muI_unit
-- name    : PositivityTheory.Xgp.W.muI_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:22.294211+00:00
-- url     : https://prove2.me/theorems/c8ccd0ef-e0f4-5e92-ab7e-59319e1018b8
-- title:
--   W: mu I unit
-- statement:
--   The W construction uses the mu I unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L197-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L197-L204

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

theorem PositivityTheory.Xgp.W.muI_unit {R : Type} [CommRing R] (hj : j ≤ N) (b : Fin N) {H H' : Matrix (Fin N) (Fin N) R}
    (hH : IsBlockDiag j H) (e : H' * H = 1) : muI N j b H' * muI N j b H = 1 := by sorry
