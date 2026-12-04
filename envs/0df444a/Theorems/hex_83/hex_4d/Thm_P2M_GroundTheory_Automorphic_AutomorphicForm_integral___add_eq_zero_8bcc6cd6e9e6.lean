-- Prove2me | Theorems.hex_83.hex_4d.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_integral___add_eq_zero_8bcc6cd6e9e6
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_integral___add_eq_zero_8bcc6cd6e9e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:20.896493+00:00
-- url     : https://prove2.me/theorems/834d7a4c-5fbf-5586-b80b-2f683fdc688d
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form integral   add eq zero 8bcc6cd6e9e6: P2 M Ground Theory Automorphic Automorphic Form integral   add eq zero 8bcc6cd6e9e6
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form integral   add eq zero 8bcc6cd6e9e6 construction uses the P2 M Ground Theory Automorphic Automorphic Form integral   add eq zero 8bcc6cd6e9e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L217-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L217-L274

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_integral___add_eq_zero_8bcc6cd6e9e6 (X : (isExpLieAlgebra K n).lieSubalgebra) {φ ψ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) (hψ : ψ ∈ centralCuspForms K n) :
    ∫ q, (starRingEnd ℂ (quotTr ((gkModuleCusp K n).ρ X φ) 1 q) * quotTr ψ 1 q +
      starRingEnd ℂ (quotTr φ 1 q) * quotTr ((gkModuleCusp K n).ρ X ψ) 1 q) ∂(quotientMeasure Γ₁ μ) = 0 := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«integral_ρ_add_eq_zero» := P2M_GroundTheory_Automorphic_AutomorphicForm_integral___add_eq_zero_8bcc6cd6e9e6
