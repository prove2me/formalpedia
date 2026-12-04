-- Prove2me | Theorems.hex_85.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_centralSection_of_mem
-- name    : GroundTheory.Automorphic.AutomorphicForm.apply_mul_centralSection_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:13:39.780203+00:00
-- url     : https://prove2.me/theorems/859c03a3-f3bf-5624-815a-3c1605e52b80
-- title:
--   Automorphic Form: apply mul central Section of mem
-- statement:
--   The Automorphic Form construction uses the apply mul central Section of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L41-L46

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

theorem GroundTheory.Automorphic.AutomorphicForm.apply_mul_centralSection_of_mem {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (x : AdelicGLn.AdelicGL K n) (s : {r : ℝ // 0 < r}) :
    (φ : AdelicGLn.AdelicGL K n → ℂ) (x * Reduction.centralSection K n s) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) x := by sorry
