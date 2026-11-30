-- Prove2me | Theorems.hex_61.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resProj_eq_local_e373933b3634
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resProj_eq_local_e373933b3634
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:21.930322+00:00
-- url     : https://prove2.me/theorems/61996fe8-d3c0-5825-a189-dc654086ddd7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Proj eq local e373933b3634: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Proj eq local e37393
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Proj eq local e373933b3634 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge res Proj eq local e373933b3634 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L46-L54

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resProj_eq_local_e373933b3634 {x z : R.R.M} (hz : z ∈ R.R.src (R.idx x)) :
    resProj R Ψ z = fun i => Ψ (segre (R.liftAt x z)) i.succ / Ψ (segre (R.liftAt x z)) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«resProj_eq_local» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_resProj_eq_local_e373933b3634
