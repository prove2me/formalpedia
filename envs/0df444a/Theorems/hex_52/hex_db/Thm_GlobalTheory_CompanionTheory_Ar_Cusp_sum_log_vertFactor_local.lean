-- Prove2me | Theorems.hex_52.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sum_log_vertFactor_local
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.sum_log_vertFactor_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:43.257707+00:00
-- url     : https://prove2.me/theorems/52db7c13-84e8-5117-9d85-7bf7705831f3
-- title:
--   Cusp: sum log vert Factor local
-- statement:
--   The Cusp construction uses the sum log vert Factor local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L99-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L99-L118

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_46.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.sum_log_vertFactor_local (D : ComponentData II Ψ K J Ω W) (M : XModel D) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p ∈ D.S) {U : Set M.Xc} (hU : IsOpen U) {s : M.Xc → (Σ k, J k) → ℂ}
    (hs : ∀ y ∈ U, s y ∈ mcPts (mCoordIdeal D.y)) (hh : ∀ p, M.atlas.HoloOn U fun y => s y p)
    {y₀ : M.Xc} (hy₀ : y₀ ∈ U) :
    ∃ U' : Set M.Xc, IsOpen U' ∧ y₀ ∈ U' ∧ U' ⊆ U ∧ ∃ G : M.Xc → ℂ, M.atlas.HoloOn U' G ∧
      ∀ y ∈ U', ∑ p ∈ F, Real.log (D.vertFactor p (s y)) = (G y).re := by sorry
