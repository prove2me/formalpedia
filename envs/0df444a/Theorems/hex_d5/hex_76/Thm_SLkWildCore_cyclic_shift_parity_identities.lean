-- Prove2me | Theorems.hex_d5.hex_76.Thm_SLkWildCore_cyclic_shift_parity_identities
-- name    : SLkWildCore.cyclic_shift_parity_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:17:33.515561+00:00
-- url     : https://prove2.me/theorems/d576a821-118b-505d-bf58-d06854acdd4a
-- title:
--   Cyclic shift parity identities: Universal sign-parity identities powering the cyclic-shift bidiagonalization proof of Theorem 3
-- statement:
--   Universal sign-parity identities powering the cyclic-shift bidiagonalization proof of Theorem 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SLkWildCore.cyclic_shift_parity_identities` from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L449-L467

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.cyclic_shift_parity_identities (k q d : Nat) (hd : d + 1 ≤ k) :
    (2 * q * (k - 1)) % 2 = 0 ∧
    (k * (k - 1)) % 2 = 0 ∧
    ((k - 1 - d) * (k + d)) % 2 = 0 := by sorry
