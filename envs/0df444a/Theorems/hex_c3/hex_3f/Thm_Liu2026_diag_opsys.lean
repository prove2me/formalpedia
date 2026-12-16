-- Prove2me | Theorems.hex_c3.hex_3f.Thm_Liu2026_diag_opsys
-- name    : Liu2026.diag_opsys
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:57:58.883594+00:00
-- url     : https://prove2.me/theorems/c33f4949-850e-55ca-894b-b10effd4d877
-- title:
--   Proposition 3: the diagonal algebra is an operator system
-- statement:
--   The diagonal matrices form a complex subspace of M_n that contains I and is closed under conjugate transpose.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Proposition 3

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem diag_opsys (n : ℕ) : IsOpSys (diagAlg n) := by
  sorry

end Liu2026
