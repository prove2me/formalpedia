-- Prove2me | Theorems.hex_cb.hex_a5.Thm_PositivityTheory_Xgp_W_Swp_minor_colsB_eq_zero
-- name    : PositivityTheory.Xgp.W.Swp.minor_colsB_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:09:24.744096+00:00
-- url     : https://prove2.me/theorems/cba5dee8-b287-5895-a937-3950bd374a50
-- title:
--   Swp: minor cols B eq zero
-- statement:
--   The Swp construction uses the minor cols B eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L82-L85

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
open PositivityTheory.Xgp.W.Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s
variable {R : Type} [CommRing R]

theorem PositivityTheory.Xgp.W.Swp.minor_colsB_eq_zero {A : Matrix (Fin N) (Fin N) R} (hA : IsBlockDiag j A) (I : Finset (Fin N))
    (hI : ¬ IsStepRows N j a I) : minorIJ A I (colsB N j a ca cb) = 0 := by sorry
