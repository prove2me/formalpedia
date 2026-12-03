-- Prove2me | Theorems.hex_7a.hex_68.Thm_PositivityTheory_Xgp_c_sqsys_log_eval_smul
-- name    : PositivityTheory.Xgp.c_sqsys.log_eval_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:55:32.382318+00:00
-- url     : https://prove2.me/theorems/7a68b552-1449-5fd2-9dd0-71c1281f766b
-- title:
--   c sqsys: log eval smul
-- statement:
--   The c sqsys construction uses the log eval smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LognormOrbit.lean#L98-L108

import Mathlib
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem PositivityTheory.Xgp.c_sqsys.log_eval_smul {g : MRing ι} {dg : K → ℕ} (hg : IsMultiHomog g dg) (c : K → ℂ) (hc : ∀ k, c k ≠ 0)
    {z : (Σ k, ι k) → ℂ} (h0 : eval z (map (Int.castRingHom ℂ) g) ≠ 0) :
    eval (fun q => c q.1 * z q) (map (Int.castRingHom ℂ) g) ≠ 0 ∧
    Real.log ‖eval (fun q => c q.1 * z q) (map (Int.castRingHom ℂ) g)‖ =
      Real.log ‖eval z (map (Int.castRingHom ℂ) g)‖ + ∑ k, (dg k : ℝ) * Real.log ‖c k‖ := by sorry
