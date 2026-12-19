-- Prove2me | Theorems.hex_68.hex_f5.Thm_Nishibuchi2026_lemma3
-- name    : Nishibuchi2026.lemma3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:54:31.899389+00:00
-- url     : https://prove2.me/theorems/68f52152-65c8-5441-a22b-ae2cef2cf42c
-- title:
--   Lemma 3: if q = 15Nn + 1 is a Wall-Sun-Sun prime then det K_n ≠ 0
-- statement:
--   For 1/2 <= θ < 1, N, n >= 1 with θ N a natural number, if 15 N n + 1 is a Wall-Sun-Sun prime then det K_n ≠ 0.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Lemma 3

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem lemma3 (θ : ℚ) (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1) (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hint : ∃ z : ℕ, θ * N = z) (hw : IsWSS (15 * N * n + 1)) :
    (Kmat θ (N * n)).det ≠ 0 := by
  sorry

end Nishibuchi2026
