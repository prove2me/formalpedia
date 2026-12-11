-- Prove2me | Theorems.hex_5f.hex_fa.Thm_HKOT23_FiniteSampler_special_unitary_tensor_embedding
-- name    : HKOT23.FiniteSampler.special_unitary_tensor_embedding
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T18:21:48.474309+00:00
-- url     : https://prove2.me/theorems/5ffa8074-76ff-5d86-8fde-d89501a56ca2
-- title:
--   Special-unitary embedding with idle wires
-- statement:
--   Tensoring by identity and reindexing defines a continuous homomorphism into the ambient special unitary group.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix
open scoped Kronecker

theorem HKOT23.FiniteSampler.special_unitary_tensor_embedding {I J X : Type*}
    [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J] [DecidableEq X]
    (e : I × J ≃ X) :
    ∃ F : Matrix.specialUnitaryGroup I ℂ →* Matrix.specialUnitaryGroup X ℂ,
      Continuous F ∧ ∀ U, (F U).val =
        Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ)) := by sorry
