-- Prove2me | Theorems.hex_a5.hex_9d.Thm_PositivityTheory_Xgp_c_algsq_LC_prod_deg
-- name    : PositivityTheory.Xgp.c_algsq.LC.prod_deg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:15.493251+00:00
-- url     : https://prove2.me/theorems/a59d3b55-d770-5378-b575-991c6395ab95
-- title:
--   LC: prod deg
-- statement:
--   The LC construction uses the prod deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L254-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L254-L279

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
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

theorem PositivityTheory.Xgp.c_algsq.LC.prod_deg {τ : Ψ} {a : Fin N} {k₀ : K} (hk : M.blk (τ, a) = some k₀) (e : Option K → L) (he : ∀ o, e o ≠ 0)
    {dg dh : Option K → ℕ} (hd : ∀ o : Option K, (dg o : ℤ) - dh o = o.elim 1 fun k =>
      -(fun k => ∑ p, xiCoef τ a p * M.dy p k) k - (if M.blk (τ, a) = some k then 1 else 0)) :
    (∏ o, e o ^ dh o) * e none = (∏ o, e o ^ dg o) * e (some k₀) *
      ∏ p, ((∏ k : NonPluckerBlocks M.blk, e (some k.1) ^ M.b p k)⁻¹ * (M.blk p).elim 1 fun k => e (some k)) ^ xiCoef τ a p := by sorry
