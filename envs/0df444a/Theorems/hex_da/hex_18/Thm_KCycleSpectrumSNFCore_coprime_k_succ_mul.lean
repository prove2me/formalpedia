-- Prove2me | Theorems.hex_da.hex_18.Thm_KCycleSpectrumSNFCore_coprime_k_succ_mul
-- name    : KCycleSpectrumSNFCore.coprime_k_succ_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:37:02.576364+00:00
-- url     : https://prove2.me/theorems/da187c64-fa0f-5b48-85d4-29915f041eb8
-- title:
--   Coprime k succ mul (ARR-2026-7F5A6A5WXB82Y85R)
-- statement:
--   Formalized theorem `KCycleSpectrumSNFCore.coprime_k_succ_mul` from **Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cycle-Power Distance Matrices D(C_n^k)** (`ARR-2026-7F5A6A5WXB82Y85R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KCycleSpectrumSNFCore.lean` (`ARR-2026-7F5A6A5WXB82Y85R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cy", AIRR.SCIENCE record ARR-2026-7F5A6A5WXB82Y85R, https://airr.science/papers/ARR-2026-7F5A6A5WXB82Y85R/ â€” src/lean/KCycleSpectrumSNFCore.lean#L30-L38

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem KCycleSpectrumSNFCore.coprime_k_succ_mul (k q : Nat) : Nat.gcd k (q * k + 1) = 1 := by sorry
