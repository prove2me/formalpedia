-- Prove2me | Theorems.hex_85.hex_08.Thm_GroundTheory_Automorphic_exists_algEquiv_quadraticAlgebra
-- name    : GroundTheory.Automorphic.exists_algEquiv_quadraticAlgebra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:57:06.660147+00:00
-- url     : https://prove2.me/theorems/85082da6-8bde-58e8-8b92-b3c2e9787ac3
-- title:
--   Automorphic: exists alg Equiv quadratic Algebra
-- statement:
--   The Automorphic construction uses the exists alg Equiv quadratic Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L37-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L37-L102

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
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
open Module Matrix TensorProduct
variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]

theorem GroundTheory.Automorphic.exists_algEquiv_quadraticAlgebra (h2 : (2 : K) ≠ 0) :
    ∃ (d : K) (ψ : E ≃ₐ[K] QuadraticAlgebra K d 0), (∀ r : K, r ^ 2 ≠ d) ∧
      ∀ x, ψ (conj K E x) = star (ψ x) := by sorry
