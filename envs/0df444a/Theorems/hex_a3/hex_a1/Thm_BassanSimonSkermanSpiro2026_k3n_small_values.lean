-- Prove2me | Theorems.hex_a3.hex_a1.Thm_BassanSimonSkermanSpiro2026_k3n_small_values
-- name    : BassanSimonSkermanSpiro2026.k3n_small_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:41:22.475275+00:00
-- url     : https://prove2.me/theorems/a3a10bc6-8076-5865-aae2-eb8f23b8903a
-- title:
--   Lemma 2.7 at n = 1, 4, 7
-- statement:
--   K_{3,1}, K_{3,4} and K_{3,7} have conductance 1, 3/5 and 11/19, matching (5n - 2)/(9n - 6).
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Lemma 2.7, checked at small n

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem k3n_small_values :
    conductance (K3Rest 4) = 1 ∧ conductance (K3Rest 7) = 3 / 5 ∧
      conductance (K3Rest 10) = 11 / 19 := by sorry

end BassanSimonSkermanSpiro2026
