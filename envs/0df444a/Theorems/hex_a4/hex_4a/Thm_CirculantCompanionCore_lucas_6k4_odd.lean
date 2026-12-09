-- Prove2me | Theorems.hex_a4.hex_4a.Thm_CirculantCompanionCore_lucas_6k4_odd
-- name    : CirculantCompanionCore.lucas_6k4_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:37:23.961071+00:00
-- url     : https://prove2.me/theorems/a44a28d5-a383-5c0d-a846-cdf1894689fc
-- title:
--   Lucas 6k4 odd: 16. Oddness of L_{6k+4}: L_{6k+4} % 2 = 1
-- statement:
--   16. Oddness of L_{6k+4}: L_{6k+4} % 2 = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lucas_6k4_odd` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L147-L158

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lucas_6k4_odd (k : Nat) :
    lucas (6 * k + 4) % 2 = 1 := by sorry
