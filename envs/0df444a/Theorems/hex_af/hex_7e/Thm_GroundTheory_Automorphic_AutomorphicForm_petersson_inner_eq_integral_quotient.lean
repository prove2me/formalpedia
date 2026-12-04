-- Prove2me | Theorems.hex_af.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_petersson_inner_eq_integral_quotient
-- name    : GroundTheory.Automorphic.AutomorphicForm.petersson_inner_eq_integral_quotient
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-04T09:14:39.38555+00:00
-- url     : https://prove2.me/theorems/af7e8fd2-a9a0-580a-b291-a01ad6bb7cad
-- title:
--   Automorphic Form: petersson inner eq integral quotient
-- statement:
--   The Automorphic Form construction uses the petersson inner eq integral quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L145-L152

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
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

theorem GroundTheory.Automorphic.AutomorphicForm.petersson_inner_eq_integral_quotient (φ ψ : cuspForms K n) :
    inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) =
      ∫ q, starRingEnd ℂ (cuspQuot φ.2.1.isLeftInvariant q) * cuspQuot ψ.2.1.isLeftInvariant q
        ∂(quotientMeasure Γ₁ μ) := by sorry
