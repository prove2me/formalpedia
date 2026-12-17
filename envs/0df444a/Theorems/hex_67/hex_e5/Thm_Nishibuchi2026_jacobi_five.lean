-- Prove2me | Theorems.hex_67.hex_e5.Thm_Nishibuchi2026_jacobi_five
-- name    : Nishibuchi2026.jacobi_five
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:26:47.953002+00:00
-- url     : https://prove2.me/theorems/67e52fe2-89c8-5cf3-b1b0-1b6893e7dbe6
-- title:
--   The Legendre symbol (p/5) by residue class
-- statement:
--   For every natural p, jacobiSym p 5 is 0 if 5 divides p, 1 if p ≡ ±1 mod 5, and -1 if p ≡ ±2 mod 5.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Introduction

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem jacobi_five (p : ℕ) : jacobiSym (p : ℤ) 5 =
    if p % 5 = 0 then 0 else if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  sorry

end Nishibuchi2026
