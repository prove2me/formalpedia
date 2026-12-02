-- Prove2me | Theorems.hex_b8.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_aeval_laplacian_sliceL_eq_zero_of_isSmoothKZ
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_aeval_laplacian_sliceL_eq_zero_of_isSmoothKZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:44.97515+00:00
-- url     : https://prove2.me/theorems/b8ba6b6b-b26c-51cf-bf7b-95e447df539d
-- title:
--   Automorphic Form: exists aeval laplacian slice L eq zero of is Smooth KZ
-- statement:
--   The Automorphic Form construction uses the exists aeval laplacian slice L eq zero of is Smooth KZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L230-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L230-L292

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)

theorem GroundTheory.Automorphic.AutomorphicForm.exists_aeval_laplacian_sliceL_eq_zero_of_isSmoothKZ {φ : AdelicGLn.AdelicGL K n → ℂ}
    (hφ : IsSmoothKZ φ) {d : ℕ} (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra K n).lieSubalgebra)
    (ε : Fin d → ℝ) (B : LinearMap.BilinForm ℝ (isExpLieAlgebra K n).lieSubalgebra)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (horth : ∀ i j, B (b i) (b j) = if i = j then ε i else 0)
    (hsymm : ∀ X Y : (isExpLieAlgebra K n).lieSubalgebra, B X Y = B Y X)
    (hinv : ∀ X Y Z : (isExpLieAlgebra K n).lieSubalgebra, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆)
    (hK : ∀ i, ε i = -1 → ∀ t : ℝ,
      (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie (b i)) ∈ archCompact K n) :
    ∃ P : Polynomial ℂ, P.Monic ∧ 0 < P.natDegree ∧ ∀ g,
      Polynomial.aeval ((isExpLieAlgebra K n).laplacian (F := ℂ) b) P
        (sliceL g ⟨φ, hφ.isSmooth.1⟩) = 0 := by sorry
