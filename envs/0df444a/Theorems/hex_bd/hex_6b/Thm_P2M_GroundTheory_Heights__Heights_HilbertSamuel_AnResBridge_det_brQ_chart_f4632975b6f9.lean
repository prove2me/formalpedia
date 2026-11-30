-- Prove2me | Theorems.hex_bd.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_det_brQ_chart_f4632975b6f9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_det_brQ_chart_f4632975b6f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:13.628165+00:00
-- url     : https://prove2.me/theorems/bd6b0980-981b-5893-8e27-40bdfbb803dc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge det br Q chart f4632975b6f9: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge det br Q chart f4632975b6f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge det br Q chart f4632975b6f9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge det br Q chart f4632975b6f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeFlat.lean#L97-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeFlat.lean#L97-L120

import Mathlib
import Definitions.hex_a4.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeE
import Definitions.hex_16.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeK
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_5a.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeAnalytic
import Definitions.hex_ef.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeFlat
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ} (R : AnRes P J e)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_det_brQ_chart_f4632975b6f9 (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) {x : R.X}
    {j k : Fin R.A.n} (hj : x ∈ (R.A.chart j).source) (hk : x ∈ (R.A.chart k).source)
    (h0 : Ψ (segre (R.lift x x)) 0 ≠ 0) :
    LinearMap.det (fderiv ℂ (brQ R Ψ ∘ (R.A.chart j).symm) (R.A.chart j x) :
        (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) =
      LinearMap.det (fderiv ℂ (brQ R Ψ ∘ (R.A.chart k).symm) (R.A.chart k x) :
        (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) *
      LinearMap.det (fderiv ℂ (R.A.chart k ∘ (R.A.chart j).symm) (R.A.chart j x) :
        (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«det_brQ_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_det_brQ_chart_f4632975b6f9
