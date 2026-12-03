-- Prove2me | Theorems.hex_5d.hex_89.Thm_P2M_PositivityTheory_Xgp_c_algsq_LC_zpow_sum__f184d0eaae47
-- name    : P2M_PositivityTheory_Xgp_c_algsq_LC_zpow_sum__f184d0eaae47
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:15.605965+00:00
-- url     : https://prove2.me/theorems/5d894093-82a1-59d3-ace8-21a558216306
-- title:
--   P2 M Positivity Theory Xgp c algsq LC zpow sum  f184d0eaae47: P2 M Positivity Theory Xgp c algsq LC zpow sum  f184d0eaae47
-- statement:
--   The P2 M Positivity Theory Xgp c algsq LC zpow sum  f184d0eaae47 construction uses the P2 M Positivity Theory Xgp c algsq LC zpow sum  f184d0eaae47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L248-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L248-L252

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
import Theorems.hex_20.hex_74.Thm_P2M_PositivityTheory_Xgp_W_zpow_sum__9a57b1ec8eea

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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_algsq PositivityTheory.Xgp.c_algsq.LC
open GlobalTheory.CompanionTheory.Ar.PB.CPts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j) {L : Type} [Field L]

theorem P2M_PositivityTheory_Xgp_c_algsq_LC_zpow_sum__f184d0eaae47 {σ : Type} (S : Finset σ) {x : L} (hx : x ≠ 0) (n : σ → ℤ) :
    x ^ (∑ p ∈ S, n p) = ∏ p ∈ S, x ^ n p := by sorry

alias «PositivityTheory».«Xgp».«c_algsq».«LC».«zpow_sum'» := P2M_PositivityTheory_Xgp_c_algsq_LC_zpow_sum__f184d0eaae47
