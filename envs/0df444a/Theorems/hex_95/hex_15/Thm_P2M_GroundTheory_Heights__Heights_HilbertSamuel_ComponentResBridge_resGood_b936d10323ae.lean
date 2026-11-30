-- Prove2me | Theorems.hex_95.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resGood_b936d10323ae
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resGood_b936d10323ae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:47.747034+00:00
-- url     : https://prove2.me/theorems/951565a5-48f0-5fb1-956a-1a949abad615
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Good b936d10323ae: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Good b936d10323ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Good b936d10323ae construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Good b936d10323ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L39-L44

import Mathlib
import Definitions.hex_f2.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResFibreSum
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_9e.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FourierIntegralBound
import Definitions.hex_ea.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSumSheet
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (Res logH)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {W : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}
  (R : Res ι W e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resGood_b936d10323ae {x : R.R.M} (hx : x ∉ resBad R Ψ) (j : Fin R.atlas.n) (hj : x ∈ (R.atlas.chart j).source) :
    AnalyticAt ℂ (resProj R Ψ ∘ (R.atlas.chart j).symm) (R.atlas.chart j x) ∧
      LinearMap.det (fderiv ℂ (resProj R Ψ ∘ (R.atlas.chart j).symm) (R.atlas.chart j x) :
        (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«resGood» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resGood_b936d10323ae
