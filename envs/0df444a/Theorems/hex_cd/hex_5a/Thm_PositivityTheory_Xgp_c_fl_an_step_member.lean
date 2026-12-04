-- Prove2me | Theorems.hex_cd.hex_5a.Thm_PositivityTheory_Xgp_c_fl_an_step_member
-- name    : PositivityTheory.Xgp.c_fl_an.step_member
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:46:21.047294+00:00
-- url     : https://prove2.me/theorems/cd5adc8f-af6d-5dd0-86ea-347e712a64db
-- title:
--   c fl an: step member
-- statement:
--   The c fl an construction uses the step member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFlAn.lean#L39-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFlAn.lean#L39-L81

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_26.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelAnalyticDataExists
import Definitions.hex_39.hex_76.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_NotMemTop
import Definitions.hex_68.hex_76.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJOneSelf
import Definitions.hex_e1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackThirdStatement
import Definitions.hex_c1.hex_bd.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFlAn
import Theorems.hex_4a.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_step_member
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback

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
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fl_an
open GlobalTheory.CompanionTheory.Ar.PB.FA GlobalTheory.CompanionTheory.Ar.PB.StepW
open scoped ContDiff
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}

theorem PositivityTheory.Xgp.c_fl_an.step_member [Fintype Ψ] [DecidableEq Ψ]
    (M : FlagModel y Ψ N j) {n e : ℕ} (BM : BaseMetric M n) (R : AnLogRes (mCoordIdeal y) ⊤ e)
    (pr : R.X → BM.Rb.X) (hp : HoloMap R.A BM.Rb.A pr)
    (hbd : bdry BM.s = ∅) (hh : ∀ p, BM.hom p = fsHerm ι (M.dy p))
    (hb : ∀ x, SameOrbit (basePart M.blk (R.lift x x)) (BM.Rb.lift (pr x) (pr x)))
    (pL : IsPotential R.A (BM.L.pullback pr hp.1))
    (sL : IsSection R.A (BM.L.pullback pr hp.1) fun x y => BM.s (pr x) (pr y))
    (nL : IsSNC R.A (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) BM.m fun k => pr ⁻¹' BM.W k)
    (p : Ψ × Fin N) :
    ∃ C₅ : ℝ, IsStepMember BM R pr hp p 0 (fun _ => 0) (fun _ => fsHerm ι (M.dy p)) C₅ C₅
      (Real.exp (-Real.exp 1)) := by sorry
