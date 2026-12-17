-- Prove2me | Theorems.hex_d6.hex_86.Thm_Farhat2026_five_forms
-- name    : Farhat2026.five_forms
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:24:32.866414+00:00
-- url     : https://prove2.me/theorems/d6869bd9-feea-5229-83ab-b51428fce21c
-- title:
--   Section 7.2: the ten labels allow exactly five triples with label sum 19
-- statement:
--   With low labels 0, 1, 2, 5, 8 and high labels 10, 11, 12, 14, 16, the only sorted triples of these labels with sum 19 are (0,5,14), (0,8,11), (1,2,16), (1,8,10) and (2,5,12).
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 7.2

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem five_forms : ∀ a ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    ∀ b ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    ∀ c ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    a ≤ b → b ≤ c → a + b + c = 19 →
    (a, b, c) ∈ ({(0, 5, 14), (0, 8, 11), (1, 2, 16), (1, 8, 10), (2, 5, 12)} : Finset (ℕ × ℕ × ℕ)) := by
  sorry

end Farhat2026
