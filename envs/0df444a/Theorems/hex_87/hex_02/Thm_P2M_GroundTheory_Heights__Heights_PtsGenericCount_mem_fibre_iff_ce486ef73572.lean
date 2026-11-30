-- Prove2me | Theorems.hex_87.hex_02.Thm_P2M_GroundTheory_Heights__Heights_PtsGenericCount_mem_fibre_iff_ce486ef73572
-- name    : P2M_GroundTheory_Heights__Heights_PtsGenericCount_mem_fibre_iff_ce486ef73572
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:53.614048+00:00
-- url     : https://prove2.me/theorems/87029082-2764-5886-9f20-bc4f89238f44
-- title:
--   P2 M Ground Theory Heights  Heights Pts Generic Count mem fibre iff ce486ef73572: P2 M Ground Theory Heights  Heights Pts Generic Count mem fibre iff ce486ef73572
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Generic Count mem fibre iff ce486ef73572 construction uses the P2 M Ground Theory Heights  Heights Pts Generic Count mem fibre iff ce486ef73572 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsGenericCount.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsGenericCount.lean#L20-L47

import Mathlib
import Definitions.hex_01.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsGenericCount
import Definitions.hex_31.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StGoodChartModel
import Definitions.hex_c7.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StComponentsGenericCount
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSheetLift
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsGenericCount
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology Matrix ComplexSets
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar IsGoodProj mcPts segre fibre IsSheet)
open GroundTheory.Heights₂.Heights.PtsGenericCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {e m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_PtsGenericCount_mem_fibre_iff_ce486ef73572 {P : Ideal (MRing ι)} (σ : Fin m ≃ ((k : K) → ι k))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (y : Fin e → ℂ) (x : Fin m → ℂ) :
    (fun i' => x (σ.symm i')) ∈ fibre P Ψ y ↔
      x ∈ projChartSet P σ Ψ ∧ chartProjMatrix σ Ψ *ᵥ x = y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsGenericCount».«mem_fibre_iff» := P2M_GroundTheory_Heights__Heights_PtsGenericCount_mem_fibre_iff_ce486ef73572
