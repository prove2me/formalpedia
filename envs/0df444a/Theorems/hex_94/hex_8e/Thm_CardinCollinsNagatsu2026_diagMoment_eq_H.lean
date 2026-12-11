-- Prove2me | Theorems.hex_94.hex_8e.Thm_CardinCollinsNagatsu2026_diagMoment_eq_H
-- name    : CardinCollinsNagatsu2026.diagMoment_eq_H
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:06.775801+00:00
-- url     : https://prove2.me/theorems/948ed9f4-2ecf-51e7-a959-bac79ba977be
-- title:
--   a_k(N) = H_N(0; 1,...,1)
-- statement:
--   For k <= N, the singleton coefficient a_k(N) equals H_N(0; 1,...,1) with k ones.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1 (Singleton blocks and the transition)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem diagMoment_eq_H (N k : ℕ) (hk : k ≤ N) :
    diagMoment N k = Hfun N 0 (fun _ : Fin k => 1) := by sorry

end CardinCollinsNagatsu2026
