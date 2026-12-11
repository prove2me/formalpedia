-- Prove2me | Theorems.hex_ad.hex_23.Thm_DephasingAugmentedBsm_thm08_lsigma_strict_ancilla_drop_hierarchy
-- name    : DephasingAugmentedBsm.thm08_lsigma_strict_ancilla_drop_hierarchy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:02:16.832259+00:00
-- url     : https://prove2.me/theorems/ad231a88-2f3a-56a1-a638-7ad42eb802ff
-- title:
--   Thm08 lsigma strict ancilla drop hierarchy: Theorem 08 (Strict Universal Three-Level Ancilla-Drop Hierarchy for L_sigma):
-- statement:
--   Theorem 08 (Strict Universal Three-Level Ancilla-Drop Hierarchy for L_sigma):
--       For EVERY `N >= 2` and EVERY full-rank state `sigma` with minimum eigenvalue `lam = L/D`
--       (`0 < L < D`) and `Sigma = Tr(sigma^{-1}) = SigN / D`:
--       Since `sum_{k != min} pi_k = 1 - lam` and `sum_{k != min} 1/pi_k >= 1/(1 - lam) > 1`,
--       we have `Sigma > 1/lam + 1` (cleared: `SigN * L > D^2 + L*D`).
--       This implies the strict universal three-level hierarchy:
--         `1/2 < 1/2 + 1/Sigma < 1/2 + lam/(1 + lam) < 1/2 + lam`
--       (i.e. `k_cb(L_sigma) < k_{d=1}(L_sigma) < k_cl(L_sigma)` for ALL N >= 2 and ALL sigma!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm08_lsigma_strict_ancilla_drop_hierarchy` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L176-L196

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm08_lsigma_strict_ancilla_drop_hierarchy (L D SigN : Int)
    (_hD : 0 < D) (hL0 : 0 < L) (_hL1 : L < D) (hSig_lb : D ^ 2 + L * D < SigN * L) :
    -- (1) 1/Sigma < lam/(1 + lam)  <=>  D*(D + L) < L * SigN
    D * (D + L) < L * SigN ∧
    -- (2) lam/(1 + lam) < lam  <=>  L*D < L*(D + L)
    L * D < L * (D + L) ∧
    -- (3) Exact Cauchy-Schwarz bound for remainder sum: 1/(1-lam) > 1  <=>  D > D - L
    D - L < D := by sorry
