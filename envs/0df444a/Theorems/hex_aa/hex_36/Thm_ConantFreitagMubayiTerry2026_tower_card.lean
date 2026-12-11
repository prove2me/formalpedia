-- Prove2me | Theorems.hex_aa.hex_36.Thm_ConantFreitagMubayiTerry2026_tower_card
-- name    : ConantFreitagMubayiTerry2026.tower_card
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:33:57.805904+00:00
-- url     : https://prove2.me/theorems/aa368820-6e45-56c7-933a-bc65c1d1d73d
-- title:
--   The field size along the tower is 2^(3^(n+t-1))
-- statement:
--   If c_1 = 2, c_{i+1} = c_i^3 and |F| = c_t^(3^n), then |F| = 2^(3^(n+t-1)).
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 3, proof of Corollary cor:orderbound

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem tower_card (c : ℕ → ℕ) (h0 : c 0 = 2) (hs : ∀ i, c (i + 1) = c i ^ 3) (n t : ℕ)
    (ht : 1 ≤ t) : c (t - 1) ^ (3 ^ n) = 2 ^ (3 ^ (n + t - 1)) := by sorry

end ConantFreitagMubayiTerry2026
