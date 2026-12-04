-- Prove2me | Theorems.hex_b9.hex_43.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_uActionCusp_eq_smul
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.exists_uActionCusp_eq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:50.549843+00:00
-- url     : https://prove2.me/theorems/b943fd80-5648-5735-8632-0e1b36e3dfd4
-- title:
--   Unitary Admissible: exists u Action Cusp eq smul
-- statement:
--   The Unitary Admissible construction uses the exists u Action Cusp eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L64-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L64-L124

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open AutomorphicForm Module Set
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Submodule ℂ (cuspForms K n))
  (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
  (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)

theorem GroundTheory.Automorphic.UnitaryAdmissible.exists_uActionCusp_eq_smul (hirr : (cuspSubmodule K n U hρ hσ hτ).IsIrreducible) (u : UEnv K n)
    (hu : u ∈ (isExpLieAlgebra K n).centerU)
    (hcomm : ∀ k φ, archCompactRepCusp K n k (uActionCusp K n u φ) =
      uActionCusp K n u (archCompactRepCusp K n k φ)) :
    ∃ c : ℂ, ∀ φ ∈ U, uActionCusp K n u φ = c • φ := by sorry
