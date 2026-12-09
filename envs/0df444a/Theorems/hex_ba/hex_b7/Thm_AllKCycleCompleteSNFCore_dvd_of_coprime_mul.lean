-- Prove2me | Theorems.hex_ba.hex_b7.Thm_AllKCycleCompleteSNFCore_dvd_of_coprime_mul
-- name    : AllKCycleCompleteSNFCore.dvd_of_coprime_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:52:49.871275+00:00
-- url     : https://prove2.me/theorems/bab7b428-dc12-5158-b967-ea3d7fac6dd8
-- title:
--   Dvd of coprime mul (ARR-2026-1FMK91QSZQ8QASAT)
-- statement:
--   Formalized theorem `AllKCycleCompleteSNFCore.dvd_of_coprime_mul` from **Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual Bezout Ramps** (`ARR-2026-1FMK91QSZQ8QASAT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L71-L76

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.dvd_of_coprime_mul {d a b : Nat} (hcop : Nat.gcd d a = 1) (hdvd : d ∣ a * b) : d ∣ b := by sorry
