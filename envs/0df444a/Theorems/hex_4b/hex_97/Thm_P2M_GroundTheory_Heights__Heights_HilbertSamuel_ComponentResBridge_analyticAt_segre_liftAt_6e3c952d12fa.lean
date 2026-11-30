-- Prove2me | Theorems.hex_4b.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_analyticAt_segre_liftAt_6e3c952d12fa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_analyticAt_segre_liftAt_6e3c952d12fa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:13:04.269328+00:00
-- url     : https://prove2.me/theorems/4b978e64-4f6b-5b2b-b6d7-62f5d31457c7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge analytic At segre lift At 6e3c952d12fa: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge analytic At segr
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge analytic At segre lift At 6e3c952d12fa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge analytic At segre lift At 6e3c952d12fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L56-L64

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_analyticAt_segre_liftAt_6e3c952d12fa (x : R.R.M) (j : Fin R.atlas.n) {u : Fin e → ℂ}
    (hu : u ∈ (R.atlas.chart j).target ∩ (R.atlas.chart j).symm ⁻¹' R.R.src (R.idx x)) :
    AnalyticAt ℂ (fun v => Ψ (segre (R.liftAt x ((R.atlas.chart j).symm v)))) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«analyticAt_segre_liftAt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_analyticAt_segre_liftAt_6e3c952d12fa
