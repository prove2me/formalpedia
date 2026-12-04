-- Prove2me | Theorems.hex_b7.hex_30.Thm_GroundTheory_Automorphic_UnitaryAdmissible_aeval_apply_eq_of_eqOn
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.aeval_apply_eq_of_eqOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:41.377128+00:00
-- url     : https://prove2.me/theorems/b730d17a-1bf8-5c23-bef6-dd679f0c3f8f
-- title:
--   Unitary Admissible: aeval apply eq of eq On
-- statement:
--   The Unitary Admissible construction uses the aeval apply eq of eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L184-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean#L184-L191

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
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

theorem GroundTheory.Automorphic.UnitaryAdmissible.aeval_apply_eq_of_eqOn {V : Type*} [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V)
    (W : Submodule ℂ V) (hA : ∀ w ∈ W, A w ∈ W) (hAB : ∀ w ∈ W, A w = B w) (q : Polynomial ℂ)
    {w : V} (hw : w ∈ W) : Polynomial.aeval A q w = Polynomial.aeval B q w := by sorry
