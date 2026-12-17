-- Prove2me | Theorems.hex_db.hex_00.Thm_Nishibuchi2026_fibIndex_dvd
-- name    : Nishibuchi2026.fibIndex_dvd
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:27:38.104751+00:00
-- url     : https://prove2.me/theorems/db004745-5011-5ee8-88fe-e4ae0ce03b62
-- title:
--   F_{p-(p/5)} ≡ 0 mod p for every prime p
-- statement:
--   For every prime p, p divides F_{p-(p/5)}.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Introduction

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem fibIndex_dvd (p : ℕ) (hp : p.Prime) : p ∣ Nat.fib (fibIndex p) := by
  sorry

end Nishibuchi2026
