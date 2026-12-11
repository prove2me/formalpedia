-- Prove2me | Theorems.hex_5c.hex_61.Thm_CardinCollinsNagatsu2026_prop_2_1
-- name    : CardinCollinsNagatsu2026.prop_2_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:23:31.630248+00:00
-- url     : https://prove2.me/theorems/5c61b0b7-e17c-50a3-92d7-d37d38242b22
-- title:
--   The direct formula for block-centered moments
-- statement:
--   For blocks E_1,...,E_T of positions, E prod_t [Z_t] = sum over A subset of [T] of (-1)^{T-|A|} p_N(union_{t in A} E_t) prod_{t not in A} p_N(E_t).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 2.1, Proposition (direct formula, label prop:direct)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem prop_2_1 {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N)) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      ∑ A ∈ (univ : Finset (Fin T)).powerset,
        (-1 : ℝ) ^ (T - A.card) * matchProb N (A.biUnion E) *
          ∏ t ∈ univ \ A, matchProb N (E t) := by sorry

end CardinCollinsNagatsu2026
