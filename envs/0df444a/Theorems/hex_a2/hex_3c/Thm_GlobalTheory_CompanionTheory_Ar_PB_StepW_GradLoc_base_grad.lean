-- Prove2me | Theorems.hex_a2.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_base_grad
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.base_grad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:12:26.471597+00:00
-- url     : https://prove2.me/theorems/a23c74d1-12c1-508f-9a40-7816268e964a
-- title:
--   Grad Loc: base grad
-- statement:
--   The Grad Loc construction uses the base grad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L327-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L327-L400

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.base_grad {M : FlagModel y Ψ N j} (BM : BaseMetric M n) {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) (pr : X → BM.Rb.X) (hp : HoloMap A BM.Rb.A pr) (i : Fin A.n) (x₀ : X)
    (hi : x₀ ∈ (A.chart i).source) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ᶠ u in nhds (A.chart i x₀), ∀ (l : Fin BM.q) (τ : Ψ) (a b : Fin N),
      pr ((A.chart i).symm u) ∈ BM.O l \ bdry BM.s →
      DifferentiableAt ℝ (fun y => BM.G l τ (pr ((A.chart i).symm y)) a b) u ∧
      ‖fderiv ℝ (fun y => BM.G l τ (pr ((A.chart i).symm y)) a b) u‖ ≤
        c₁ * rW BM.L BM.s (pr ((A.chart i).symm u)) ^ |BM.Cst| *
          Real.exp (rW BM.L BM.s (pr ((A.chart i).symm u)) / 2) := by sorry
