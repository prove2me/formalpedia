-- Prove2me | Theorems.hex_d4.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_sheet_cxHessian
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Push.sheet_cxHessian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:40:08.365132+00:00
-- url     : https://prove2.me/theorems/d4b5d687-2575-59f6-a127-09d3aa1ade5d
-- title:
--   Push: sheet cx Hessian
-- statement:
--   The Push construction uses the sheet cx Hessian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartIntegralPotentialLocallyFinite.lean#L138-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartIntegralPotentialLocallyFinite.lean#L138-L171

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Definitions.hex_f8.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartIntegralPotentialLocallyFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.Push.sheet_cxHessian (M : CxModel P e) {σ : (Fin e → ℂ) → (Fin e → ℂ)}
    {γ' : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {y u : Fin e → ℂ} {x : M.Xc} {j : Fin M.atlas.n}
    (hσ : AnalyticAt ℂ σ y) (hσy : σ y = u) (hu : u ∈ (M.atlas.chart j).target)
    (hsu : (M.atlas.chart j).symm u = x) (hγ' : AnalyticAt ℂ γ' y)
    (hpts : ∀ᶠ y' in 𝓝 y, γ' y' ∈ mcPts P ∧ M.proj (γ' y') = (M.atlas.chart j).symm (σ y'))
    (L : HermLine ι) (r : ℝ) (ϕ : M.Xc → ℝ)
    (hϕ : ContDiffAt ℝ 2 (ϕ ∘ (M.atlas.chart j).symm) u)
    {U : Set M.Xc} (hU : IsOpen U) (hxU : x ∈ U) {s : M.Xc → (Σ k, ι k) → ℂ}
    (hs : ∀ y' ∈ U, s y' ∈ mcPts P ∧ M.proj (s y') = y')
    (hsa : ∀ p, M.atlas.HoloOn U fun y' => s y' p) {G : M.Xc → ℂ} (hG : M.atlas.HoloOn U G)
    (hpot : ∀ y' ∈ U, ϕ y' - r * Real.log (L.h (s y')) = (G y').re) :
    cxHessian (fun y' => r * Real.log (L.h (γ' y'))) y =
      cxHessian ((ϕ ∘ (M.atlas.chart j).symm) ∘ σ) y := by sorry
