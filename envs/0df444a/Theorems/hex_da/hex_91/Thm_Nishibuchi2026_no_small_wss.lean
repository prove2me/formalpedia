-- Prove2me | Theorems.hex_da.hex_91.Thm_Nishibuchi2026_no_small_wss
-- name    : Nishibuchi2026.no_small_wss
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:30:01.165647+00:00
-- url     : https://prove2.me/theorems/da912a2b-462a-5622-9653-5668ee26d6ad
-- title:
--   No Wall-Sun-Sun prime below 100
-- statement:
--   No p < 100 is a Wall-Sun-Sun prime.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Introduction (McIntosh and Roettger: none below 2·10^14)

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem no_small_wss (p : ℕ) (hp : p < 100) : ¬ IsWSS p := by
  sorry

end Nishibuchi2026
