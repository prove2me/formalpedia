-- Prove2me | Theorems.hex_b5.hex_a7.Thm_CardinCollinsNagatsu2026_permExp_monomial
-- name    : CardinCollinsNagatsu2026.permExp_monomial
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:23:07.047049+00:00
-- url     : https://prove2.me/theorems/b5a76ada-b8a0-5cdf-bb55-6785a83b494e
-- title:
--   Expectation of a monomial is p_N(E)
-- statement:
--   For any set E of positions, E[prod_{e in E} s_e] = 1/(N)_{|E|} if E is a matching and 0 otherwise.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 2.1 (The matching formula)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem permExp_monomial {N : ℕ} (E : Finset (Fin N × Fin N)) :
    permExp N (monomial E) = matchProb N E := by sorry

end CardinCollinsNagatsu2026
