-- Prove2me | Theorems.hex_c4.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_toOne
-- name    : GroundTheory.Automorphic.AutomorphicForm.apply_mul_toOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:13:44.676354+00:00
-- url     : https://prove2.me/theorems/c495e497-4cd7-50fa-9359-e8fd26c1d26d
-- title:
--   Automorphic Form: apply mul to One
-- statement:
--   The Automorphic Form construction uses the apply mul to One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L104-L109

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

theorem GroundTheory.Automorphic.AutomorphicForm.apply_mul_toOne {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (x g : AdelicGLn.AdelicGL K n) :
    (φ : AdelicGLn.AdelicGL K n → ℂ) (x * (toOne g : AdelicGLn.AdelicGL K n)) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) (x * g) := by sorry
