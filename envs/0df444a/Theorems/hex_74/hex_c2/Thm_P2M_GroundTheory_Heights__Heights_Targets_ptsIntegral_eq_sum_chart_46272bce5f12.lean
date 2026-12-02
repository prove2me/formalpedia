-- Prove2me | Theorems.hex_74.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Targets_ptsIntegral_eq_sum_chart_46272bce5f12
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ptsIntegral_eq_sum_chart_46272bce5f12
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:19.766151+00:00
-- url     : https://prove2.me/theorems/74c2d3e6-7ea4-530c-9879-b3fec9fa0649
-- title:
--   P2 M Ground Theory Heights  Heights Targets pts Integral eq sum chart 46272bce5f12: P2 M Ground Theory Heights  Heights Targets pts Integral eq sum chart 46272bce5f12
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets pts Integral eq sum chart 46272bce5f12 construction uses the P2 M Ground Theory Heights  Heights Targets pts Integral eq sum chart 46272bce5f12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartDivisorCompare.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartDivisorCompare.lean#L26-L38

import Mathlib
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a4.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisor
import Definitions.hex_d8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegral
import Definitions.hex_5d.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisorComponents
import Definitions.hex_c1.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisorLength
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegralPoints
import Definitions.hex_62.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDivisorCompare
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsSectionOn ptsIntegral pot segre divSupp IsHorizontal
  multAt divSupp_finite divSuppArith)
open GroundTheory.Heights₂.Heights (varInt localMult IsDegZeroSmooth segreChartSet segreChartComponents chartLift
  SegreChartIntegral.Statement)

theorem P2M_GroundTheory_Heights__Heights_Targets_ptsIntegral_eq_sum_chart_46272bce5f12 (hInt : SegreChartIntegral.Statement) (hPts : SegreChartIntegralPoints.Statement)
    {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {P W : Ideal (MRing ι)} {n m : ℕ}
    {σ : Fin m ≃ ((k : K) → ι k)} {i : (k : K) → ι k} {L : Fin n → HermLine ι} {g : ((Σ k, ι k) → ℂ) → ℝ} {δ : ℝ}
    {G : (Fin m → ℂ) → ℝ} {Φ : Fin n → (Fin m → ℂ) → ℝ} (hW : IsArithVar W (n + 1)) (hPW : P ≤ W)
    (hL : ∀ j, IsSmoothHerm (L j)) (hg : IsDegZeroSmooth g) (hδ : 0 < δ)
    (hsupp : ∀ z, ‖segre z i‖ < δ * ‖segre z‖ → g z = 0)
    (hgerm : ∀ x ∈ segreChartSet P σ i,
      G =ᶠ[𝓝 x] g ∘ chartLift σ i ∧ ∀ j, Φ j =ᶠ[𝓝 x] pot L j ∘ chartLift σ i) :
    ptsIntegral W (pot L) g = ∑ W' ∈ segreChartComponents W σ i, varInt W' n G Φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ptsIntegral_eq_sum_chart» := P2M_GroundTheory_Heights__Heights_Targets_ptsIntegral_eq_sum_chart_46272bce5f12
