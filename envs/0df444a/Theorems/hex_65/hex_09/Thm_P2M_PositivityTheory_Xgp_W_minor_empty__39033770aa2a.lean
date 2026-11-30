-- Prove2me | Theorems.hex_65.hex_09.Thm_P2M_PositivityTheory_Xgp_W_minor_empty__39033770aa2a
-- name    : P2M_PositivityTheory_Xgp_W_minor_empty__39033770aa2a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:45:29.416526+00:00
-- url     : https://prove2.me/theorems/6509b1ac-50bf-485a-94fd-67a1b1c0a1a1
-- title:
--   P2 M Positivity Theory Xgp W minor empty  39033770aa2a: P2 M Positivity Theory Xgp W minor empty  39033770aa2a
-- statement:
--   The P2 M Positivity Theory Xgp W minor empty  39033770aa2a construction uses the P2 M Positivity Theory Xgp W minor empty  39033770aa2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L182-L183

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

theorem P2M_PositivityTheory_Xgp_W_minor_empty__39033770aa2a {R : Type} [CommRing R] (X : Matrix (Fin N) (Fin N) R) : minorIJ X ∅ ∅ = 1 := by sorry

alias «PositivityTheory».«Xgp».«W».«minor_empty'» := P2M_PositivityTheory_Xgp_W_minor_empty__39033770aa2a
