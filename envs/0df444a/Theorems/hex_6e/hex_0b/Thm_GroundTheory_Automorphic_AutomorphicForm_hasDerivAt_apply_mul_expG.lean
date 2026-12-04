-- Prove2me | Theorems.hex_6e.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_hasDerivAt_apply_mul_expG
-- name    : GroundTheory.Automorphic.AutomorphicForm.hasDerivAt_apply_mul_expG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:13:47.567754+00:00
-- url     : https://prove2.me/theorems/6e0b7deb-ea8f-5ee4-b3ee-5bac1d649400
-- title:
--   Automorphic Form: has Deriv At apply mul exp G
-- statement:
--   The Automorphic Form construction uses the has Deriv At apply mul exp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L179-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L179-L209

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

theorem GroundTheory.Automorphic.AutomorphicForm.hasDerivAt_apply_mul_expG (φ : cuspForms K n) (X : (isExpLieAlgebra K n).lieSubalgebra)
    (g : AdelicGLn.AdelicGL K n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (φ : AdelicGLn.AdelicGL K n → ℂ)
        (g * infEmb K n ((isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie X))))
      (((gkModuleCusp K n).ρ X φ : AdelicGLn.AdelicGL K n → ℂ)
        (g * infEmb K n ((isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie X)))) t := by sorry
