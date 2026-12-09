-- Prove2me | Theorems.hex_c8.hex_51.Thm_CirculantCompanionCore_cn2_dim
-- name    : CirculantCompanionCore.cn2_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:35:31.755198+00:00
-- url     : https://prove2.me/theorems/c851c20b-ab5e-509f-9be5-4a4cf46967bf
-- title:
--   Cn2 dim: 5. Square-cycle L_-(C_n^2) multiplicity balance: (n - 4) + 4 = n for n >= 4
-- statement:
--   5. Square-cycle L_-(C_n^2) multiplicity balance: (n - 4) + 4 = n for n >= 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.cn2_dim` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L48-L51

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.cn2_dim (n : Nat) (h : 4 ≤ n) :
    (n - 4) + 4 = n := by sorry
