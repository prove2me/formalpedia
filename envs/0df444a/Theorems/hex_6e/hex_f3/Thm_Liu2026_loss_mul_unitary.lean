-- Prove2me | Theorems.hex_6e.hex_f3.Thm_Liu2026_loss_mul_unitary
-- name    : Liu2026.loss_mul_unitary
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:00:33.995503+00:00
-- url     : https://prove2.me/theorems/6ef33b66-5b56-5418-819d-87c362a6b058
-- title:
--   f(QU) = f(Q) for unitary U
-- statement:
--   The loss f is invariant under a change of logical basis by a 2 x 2 unitary.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Section 3, after equation (3)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem loss_mul_unitary (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    loss A (Q * U) = loss A Q := by
  sorry

end Liu2026
