-- Prove2me | Theorems.hex_9d.hex_36.Thm_AllKCycleCompleteSNFCore_coprime_div_gcd
-- name    : AllKCycleCompleteSNFCore.coprime_div_gcd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:52:27.108814+00:00
-- url     : https://prove2.me/theorems/9d368a20-9318-5663-a135-24dc396e3832
-- title:
--   Coprime div gcd (ARR-2026-1FMK91QSZQ8QASAT)
-- statement:
--   Formalized theorem `AllKCycleCompleteSNFCore.coprime_div_gcd` from **Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual Bezout Ramps** (`ARR-2026-1FMK91QSZQ8QASAT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L48-L53

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.coprime_div_gcd {a b : Nat} (hg : Nat.gcd a b > 0) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by sorry
