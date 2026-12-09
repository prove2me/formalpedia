-- Prove2me | Theorems.hex_61.hex_75.Thm_CirculantCompanionCore_lucas_6k1_odd
-- name    : CirculantCompanionCore.lucas_6k1_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:37:11.460154+00:00
-- url     : https://prove2.me/theorems/61751be8-6669-5a86-9879-5b03f2aa68f3
-- title:
--   Lucas 6k1 odd: 14. Oddness of L_{6k+1}: L_{6k+1} % 2 = 1
-- statement:
--   14. Oddness of L_{6k+1}: L_{6k+1} % 2 = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lucas_6k1_odd` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L121-L132

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lucas_6k1_odd (k : Nat) :
    lucas (6 * k + 1) % 2 = 1 := by sorry
