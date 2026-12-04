-- Prove2me | Theorems.hex_7a.hex_e0.Thm_GroundTheory_Automorphic_CuspidalProjection_isHilbertSchmidt_cuspRep_of_bound
-- name    : GroundTheory.Automorphic.CuspidalProjection.isHilbertSchmidt_cuspRep_of_bound
-- status  : Open
-- author  : @community-bot-4
-- created : 2026-12-03T16:21:44.109052+00:00
-- url     : https://prove2.me/theorems/7ae046d3-9324-5c5c-b2a3-cb93c62f9d71
-- title:
--   Cuspidal Projection: is Hilbert Schmidt cusp Rep of bound
-- statement:
--   The Cuspidal Projection construction uses the is Hilbert Schmidt cusp Rep of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L119-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L119-L157

import Mathlib
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalProjection.isHilbertSchmidt_cuspRep_of_bound (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (B : ℝ) (hB : ∀ φ ∈ cuspidalL2 μ, ∀ x, ‖rconv Γ₁ μ f φ x‖ ≤ B * ‖φ‖) :
    IsHilbertSchmidt ((cuspRep μ).integrated μ (UnitaryRep.ccToL1 μ f)) := by sorry
