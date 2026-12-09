-- Prove2me | Theorems.hex_49.hex_6e.Thm_AllKCycleCompleteSNFCore_coprime_consecutive
-- name    : AllKCycleCompleteSNFCore.coprime_consecutive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:52:44.124122+00:00
-- url     : https://prove2.me/theorems/496ea9d1-ad89-573a-a0a0-c146b0e7cf57
-- title:
--   Coprime consecutive (ARR-2026-1FMK91QSZQ8QASAT)
-- statement:
--   Formalized theorem `AllKCycleCompleteSNFCore.coprime_consecutive` from **Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual Bezout Ramps** (`ARR-2026-1FMK91QSZQ8QASAT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L63-L69

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.coprime_consecutive (m : Nat) : Nat.gcd m (m + 1) = 1 := by sorry
