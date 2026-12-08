-- Prove2me | Theorems.hex_7e.hex_7b.Thm_KCycleSpectrumSNFCore_thm2_coprime_singularity_divisibility_core
-- name    : KCycleSpectrumSNFCore.thm2_coprime_singularity_divisibility_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:48:49.399432+00:00
-- url     : https://prove2.me/theorems/7e7bc46e-0b84-58ef-a4f5-79886be568ce
-- title:
--   Thm2 coprime singularity divisibility core (ARR-2026-7F5A6A5WXB82Y85R)
-- statement:
--   Formalized theorem `KCycleSpectrumSNFCore.thm2_coprime_singularity_divisibility_core` from **Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cycle-Power Distance Matrices D(C_n^k)** (`ARR-2026-7F5A6A5WXB82Y85R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KCycleSpectrumSNFCore.lean` (`ARR-2026-7F5A6A5WXB82Y85R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cy", AIRR.SCIENCE record ARR-2026-7F5A6A5WXB82Y85R, https://airr.science/papers/ARR-2026-7F5A6A5WXB82Y85R/ â€” src/lean/KCycleSpectrumSNFCore.lean#L122-L175

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem KCycleSpectrumSNFCore.thm2_coprime_singularity_divisibility_core (n k D : Nat) :
    let g_k := Nat.gcd n k
    let g_A := Nat.gcd n (D * k)
    let B := (D - 1) * k + 1
    let g_B := Nat.gcd n B
    (Nat.gcd k B = 1) ∧
    (g_k ∣ g_A) ∧
    (Nat.gcd g_k g_B = 1) ∧
    (g_k > 0 → (g_A / g_k) ∣ D) ∧
    (B ≤ n → g_B ∣ (n - B)) ∧
    (Nat.gcd g_A g_B = 1 → g_A * g_B ∣ n) := by sorry
