-- Prove2me | Theorems.hex_66.hex_ad.Thm_CardinCollinsNagatsu2026_ex_shared_entry
-- name    : CardinCollinsNagatsu2026.ex_shared_entry
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:46.534896+00:00
-- url     : https://prove2.me/theorems/66ad4921-bbfb-552e-bef2-ac560e63bd8f
-- title:
--   Example: E([s_11 s_22][s_22 s_33])
-- statement:
--   For N >= 4, E([s_11 s_22][s_22 s_33]) = (N^2-2N+2)/(N^2 (N-2)(N-1)^2).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 2.2, Example (label ex:shared-entry)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem ex_shared_entry {N : ℕ} (hN : 4 ≤ N) :
    permExp N (fun g =>
      centered N (monomial (({(0, 0), (1, 1)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g *
      centered N (monomial (({(1, 1), (2, 2)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g) =
      ((N : ℝ) ^ 2 - 2 * N + 2) / ((N : ℝ) ^ 2 * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2) := by sorry

end CardinCollinsNagatsu2026
