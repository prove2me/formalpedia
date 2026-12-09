-- Prove2me | Theorems.hex_8a.hex_90.Thm_CirculantCompanionCore_lucas_6k2_odd
-- name    : CirculantCompanionCore.lucas_6k2_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:37:17.604158+00:00
-- url     : https://prove2.me/theorems/8a90abf8-2c1d-5466-a3b7-cd9cb7adc5fc
-- title:
--   Lucas 6k2 odd: 15. Oddness of L_{6k+2}: L_{6k+2} % 2 = 1
-- statement:
--   15. Oddness of L_{6k+2}: L_{6k+2} % 2 = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lucas_6k2_odd` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L134-L145

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lucas_6k2_odd (k : Nat) :
    lucas (6 * k + 2) % 2 = 1 := by sorry
