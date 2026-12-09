-- Prove2me | Theorems.hex_aa.hex_fe.Thm_KCycleSpectrumSNFCore_thm4_finite_exact_certificates
-- name    : KCycleSpectrumSNFCore.thm4_finite_exact_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:46:16.291079+00:00
-- url     : https://prove2.me/theorems/aafe2460-06ec-5663-8f59-ccb87928fd44
-- title:
--   Thm4 finite exact certificates: ! ### Theorem 4: Zero-Axiom Concrete Scalar Certificates (`decide`)
-- statement:
--   ! ### Theorem 4: Zero-Axiom Concrete Scalar Certificates (`decide`)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KCycleSpectrumSNFCore.thm4_finite_exact_certificates` from `src/lean/KCycleSpectrumSNFCore.lean` (`ARR-2026-7F5A6A5WXB82Y85R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cy", AIRR.SCIENCE record ARR-2026-7F5A6A5WXB82Y85R, https://airr.science/papers/ARR-2026-7F5A6A5WXB82Y85R/ â€” src/lean/KCycleSpectrumSNFCore.lean#L223-L239

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem KCycleSpectrumSNFCore.thm4_finite_exact_certificates :
    -- Graham-Pollak nullity certificates (including k=2 even n=6, 8 and sporadic (2,9), (3,20))
    (Nat.gcd 6 4 + Nat.gcd 6 3 - Nat.gcd 6 2 - Nat.gcd (Nat.gcd 6 4) (Nat.gcd 6 3) = 2) ∧
    (Nat.gcd 8 4 + Nat.gcd 8 3 - Nat.gcd 8 2 - Nat.gcd (Nat.gcd 8 4) (Nat.gcd 8 3) = 2) ∧
    (Nat.gcd 9 4 + Nat.gcd 9 3 - Nat.gcd 9 2 - Nat.gcd (Nat.gcd 9 4) (Nat.gcd 9 3) = 2) ∧
    (Nat.gcd 20 12 + Nat.gcd 20 10 - Nat.gcd 20 3 - Nat.gcd (Nat.gcd 20 12) (Nat.gcd 20 10) = 11) ∧
    -- Mixed coprime-singularity SNF parameters: (k, n) = (14, 36) and (14, 40)
    (Nat.gcd 36 14 = 2 ∧ Nat.gcd 36 28 = 4 ∧ Nat.gcd 36 15 = 3 ∧ Nat.gcd 4 3 = 1 ∧
     layerSum 36 14 2 = 42 ∧ 42 / (2 * 3) = 7) ∧
    (Nat.gcd 40 14 = 2 ∧ Nat.gcd 40 28 = 4 ∧ Nat.gcd 40 15 = 5 ∧ Nat.gcd 4 5 = 1 ∧
     layerSum 40 14 2 = 50 ∧ 50 / (2 * 5) = 5) ∧
    -- Nontrivial (D/q) > 1 coprime-singularity SNF parameters: (k, n) = (6, 44) and (6, 63)
    (Nat.gcd 44 6 = 2 ∧ Nat.gcd 44 24 = 4 ∧ Nat.gcd 44 19 = 1 ∧ 4 / 2 = 2 ∧
     layerSum 44 6 4 = 100 ∧ 100 / 2 = 50) ∧
    (Nat.gcd 63 6 = 3 ∧ Nat.gcd 63 36 = 9 ∧ Nat.gcd 63 31 = 1 ∧ 6 / 3 = 2 ∧
     layerSum 63 6 6 = 192 ∧ 192 / 3 = 64) := by sorry
