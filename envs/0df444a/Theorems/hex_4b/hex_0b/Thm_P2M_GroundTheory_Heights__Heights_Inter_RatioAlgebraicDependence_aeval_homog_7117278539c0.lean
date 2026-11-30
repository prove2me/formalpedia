-- Prove2me | Theorems.hex_4b.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatioAlgebraicDependence_aeval_homog_7117278539c0
-- name    : P2M_GroundTheory_Heights__Heights_Inter_RatioAlgebraicDependence_aeval_homog_7117278539c0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:08.725402+00:00
-- url     : https://prove2.me/theorems/4b0b48f3-648e-5010-bc3d-640c917e7deb
-- title:
--   P2 M Ground Theory Heights  Heights Inter Ratio Algebraic Dependence aeval homog 7117278539c0: P2 M Ground Theory Heights  Heights Inter Ratio Algebraic Dependence aeval homog 7117278539c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Ratio Algebraic Dependence aeval homog 7117278539c0 construction uses the P2 M Ground Theory Heights  Heights Inter Ratio Algebraic Dependence aeval homog 7117278539c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PRatioAlgDep.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PRatioAlgDep.lean#L22-L42

import Mathlib
import Definitions.hex_5f.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRatioAlgDep
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_77.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRatioAlgDep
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.Inter.RatioAlgebraicDependence
variable {K : Type} {ι : K → Type} {d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Inter_RatioAlgebraicDependence_aeval_homog_7117278539c0 {F : Type} [Field F] [Algebra ℤ F] (c : ∀ k, ι k) (p : Fin d → Σ k, ι k)
    (f : MvPolynomial (Fin d) ℤ) (w : (Σ k, ι k) → F) (hw : ∀ j, w ⟨(p j).1, c (p j).1⟩ ≠ 0) :
    aeval w (homog c p f) = (∏ j, w ⟨(p j).1, c (p j).1⟩) ^ f.totalDegree *
      aeval (fun j ↦ w (p j) / w ⟨(p j).1, c (p j).1⟩) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«RatioAlgebraicDependence».«aeval_homog» := P2M_GroundTheory_Heights__Heights_Inter_RatioAlgebraicDependence_aeval_homog_7117278539c0
