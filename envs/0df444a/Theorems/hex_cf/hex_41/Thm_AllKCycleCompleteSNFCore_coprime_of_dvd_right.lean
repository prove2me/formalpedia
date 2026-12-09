-- Prove2me | Theorems.hex_cf.hex_41.Thm_AllKCycleCompleteSNFCore_coprime_of_dvd_right
-- name    : AllKCycleCompleteSNFCore.coprime_of_dvd_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:52:18.151287+00:00
-- url     : https://prove2.me/theorems/cf4121f6-556e-503f-ab69-cd62b97be5e0
-- title:
--   Coprime of dvd right (ARR-2026-1FMK91QSZQ8QASAT)
-- statement:
--   Formalized theorem `AllKCycleCompleteSNFCore.coprime_of_dvd_right` from **Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual Bezout Ramps** (`ARR-2026-1FMK91QSZQ8QASAT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L39-L46

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.coprime_of_dvd_right {a b c : Nat} (h : Nat.gcd a c = 1) (hb : b ∣ c) :
    Nat.gcd a b = 1 := by sorry
