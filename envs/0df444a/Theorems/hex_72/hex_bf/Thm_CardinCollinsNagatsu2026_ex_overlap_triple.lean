-- Prove2me | Theorems.hex_72.hex_bf.Thm_CardinCollinsNagatsu2026_ex_overlap_triple
-- name    : CardinCollinsNagatsu2026.ex_overlap_triple
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:07.211158+00:00
-- url     : https://prove2.me/theorems/72bf2813-96d3-54c3-91ef-7e23668b2337
-- title:
--   Worked example: E[s_11][s_22][s_12] = (N-2)/(N^3(N-1))
-- statement:
--   For N >= 2, the expected product of the centered entries at positions (1,1), (2,2), (1,2) is (N-2)/(N^3 (N-1)).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 6.3 (Distinct singleton entries), hit formula (label eq:hit-formula)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem ex_overlap_triple {N : ℕ} (hN : 2 ≤ N) :
    permExp N (fun g => ∏ e ∈ ({(0, 0), (1, 1), (0, 1)} : Finset (Fin 2 × Fin 2)).image
      (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)), centered N (entry e) g) =
      ((N : ℝ) - 2) / ((N : ℝ) ^ 3 * ((N : ℝ) - 1)) := by sorry

end CardinCollinsNagatsu2026
