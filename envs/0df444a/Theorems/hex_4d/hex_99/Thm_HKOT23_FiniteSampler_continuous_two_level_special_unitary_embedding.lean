-- Prove2me | Theorems.hex_4d.hex_99.Thm_HKOT23_FiniteSampler_continuous_two_level_special_unitary_embedding
-- name    : HKOT23.FiniteSampler.continuous_two_level_special_unitary_embedding
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:15:37.222638+00:00
-- url     : https://prove2.me/theorems/4d99f4dd-48b3-5f42-b57d-9a23570a01ac
-- title:
--   Continuous two-coordinate embedding of special unitary gates
-- statement:
--   Embed a two-dimensional special unitary matrix into an arbitrarily positioned pair of basis vectors, acting as the identity on the complement. This is a continuous group homomorphism.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
open Matrix

theorem HKOT23.FiniteSampler.continuous_two_level_special_unitary_embedding (n : ℕ) (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) :
    ∃ E : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialUnitaryGroup (Fin (2+n)) ℂ,
      Continuous E ∧
        ∀ U, (E U).val = Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1) := by
  sorry
