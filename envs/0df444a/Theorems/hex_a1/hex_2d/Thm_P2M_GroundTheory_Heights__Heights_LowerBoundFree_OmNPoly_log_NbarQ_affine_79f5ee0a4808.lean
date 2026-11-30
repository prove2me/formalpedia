-- Prove2me | Theorems.hex_a1.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_NbarQ_affine_79f5ee0a4808
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_NbarQ_affine_79f5ee0a4808
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:07.834795+00:00
-- url     : https://prove2.me/theorems/a12d5146-6710-53c6-a392-57e7be909d0e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log Nbar Q affine 79f5ee0a4808: P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log Nbar Q affine 79f5ee0a4808
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log Nbar Q affine 79f5ee0a4808 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log Nbar Q affine 79f5ee0a4808 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L92-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L92-L143

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
open GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_NbarQ_affine_79f5ee0a4808 (X : ComponentSetting D O Lt) (B : ℕ) (t : ℝ) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    ∃ U V : ℝ, (∀ q : ℕ, 1 ≤ q → Real.log ((X.NbarQ B 1 q t).h z) = q * U + V) ∧
      Real.log ((muReg X.H X.S B t).h z) = U := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OmNPoly».«log_NbarQ_affine» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_NbarQ_affine_79f5ee0a4808
