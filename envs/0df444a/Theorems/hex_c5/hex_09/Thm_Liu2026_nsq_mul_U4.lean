-- Prove2me | Theorems.hex_c5.hex_09.Thm_Liu2026_nsq_mul_U4
-- name    : Liu2026.nsq_mul_U4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:59:12.104969+00:00
-- url     : https://prove2.me/theorems/c509a37b-a8be-5db0-9374-fd9571953e31
-- title:
--   Lemma 4(d): ||X u|| = ||X|| for u in U
-- statement:
--   Right multiplication by I, i sigma1, i sigma2 or i sigma3 preserves the Frobenius norm.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(d)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem nsq_mul_U4 (p : ℕ) (X : Matrix (Fin p) (Fin 2) ℂ) (u : Fin 4) :
    nsq (X * U4 u) = nsq X := by
  sorry

end Liu2026
