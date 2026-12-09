-- Prove2me | Theorems.hex_ca.hex_28.Thm_CirculantCompanionCore_lminus_det_even
-- name    : CirculantCompanionCore.lminus_det_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:36:30.358728+00:00
-- url     : https://prove2.me/theorems/ca284143-f2a3-5c87-a0aa-bb44c5e88f1f
-- title:
--   Lminus det even: 21. Determinant product identity for all 4 branches of L_-(C_n^2): (2*L)*(2*L) = 4*(L*L)
-- statement:
--   21. Determinant product identity for all 4 branches of L_-(C_n^2): (2*L)*(2*L) = 4*(L*L).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.lminus_det_even` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L192-L199

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.lminus_det_even (L : Nat) :
    (2 * L) * (2 * L) = 4 * (L * L) := by sorry
