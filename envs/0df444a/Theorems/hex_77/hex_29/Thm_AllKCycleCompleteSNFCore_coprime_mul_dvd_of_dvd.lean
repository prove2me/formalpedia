-- Prove2me | Theorems.hex_77.hex_29.Thm_AllKCycleCompleteSNFCore_coprime_mul_dvd_of_dvd
-- name    : AllKCycleCompleteSNFCore.coprime_mul_dvd_of_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:52:36.210457+00:00
-- url     : https://prove2.me/theorems/7729ed43-5a4a-5b00-aad9-6f6b6f2877a7
-- title:
--   Coprime mul dvd of dvd (ARR-2026-1FMK91QSZQ8QASAT)
-- statement:
--   Formalized theorem `AllKCycleCompleteSNFCore.coprime_mul_dvd_of_dvd` from **Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual Bezout Ramps** (`ARR-2026-1FMK91QSZQ8QASAT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L55-L61

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.coprime_mul_dvd_of_dvd {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by sorry
