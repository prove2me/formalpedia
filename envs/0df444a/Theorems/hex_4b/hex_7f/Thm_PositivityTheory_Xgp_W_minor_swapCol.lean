-- Prove2me | Theorems.hex_4b.hex_7f.Thm_PositivityTheory_Xgp_W_minor_swapCol
-- name    : PositivityTheory.Xgp.W.minor_swapCol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:21.384607+00:00
-- url     : https://prove2.me/theorems/4b7fe455-8309-5d49-8eb7-ad58fbe9fd3f
-- title:
--   W: minor swap Col
-- statement:
--   The W construction uses the minor swap Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L52-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L52-L77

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
variable {R : Type} [CommRing R]

theorem PositivityTheory.Xgp.W.minor_swapCol (A : Matrix (Fin N) (Fin N) R) (I S : Finset (Fin N)) {ca cb : Fin N} (hca : ca ∈ S)
    (hS : ∀ c ∈ S, c ≤ ca) (hcb : ca < cb) :
    minorIJ A I (insert cb (S.erase ca)) = minorIJ (A.updateCol ca fun r => A r cb) I S := by sorry
