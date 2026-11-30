-- Prove2me | Theorems.hex_98.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_pt_mem_4ca30bf7e3d6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_pt_mem_4ca30bf7e3d6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:17:28.519695+00:00
-- url     : https://prove2.me/theorems/9838291e-8b4c-55df-9c66-81703075a179
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge pt mem 4ca30bf7e3d6: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge pt mem 4ca30bf7e3d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge pt mem 4ca30bf7e3d6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge pt mem 4ca30bf7e3d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L23-L24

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_pt_mem_4ca30bf7e3d6 (x : R.R.M) : R.pt x ∈ ReciprocityTheory.AnForm.R.conePts W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«pt_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_pt_mem_4ca30bf7e3d6
