-- Prove2me | Theorems.hex_4d.hex_d9.Thm_DephasingAugmentedBsm_thm16_qn_all_hamming_weight_dominance
-- name    : DephasingAugmentedBsm.thm16_qn_all_hamming_weight_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:02:53.271032+00:00
-- url     : https://prove2.me/theorems/4dd90367-67c1-5ab8-bdbb-1da6074079d0
-- title:
--   Thm16 qn all hamming weight dominance: Theorem 16 (Exact All-Hamming-Weight Dominance on Secularized Thermal Hypercubes L_{Q_n}(a,b;g)):
-- statement:
--   Theorem 16 (Exact All-Hamming-Weight Dominance on Secularized Thermal Hypercubes L_{Q_n}(a,b;g)):
--       For any vertex of Hamming weight `0 <= k <= n` on `Q_n(a, b; g)` (`0 < a <= b`),
--       `M^{(k)}(g; 0) >= 0` iff `1 - 2*theta_k(g; 0) * (2*(n-k)*a*b^2/(a+3b) + 2*k*b*a^2/(3a+b)) >= 0`.
--       Since `a*b^2/(a+3b) - b*a^2/(3a+b) = a*b*(b-a)*(b+a) / ((a+3b)*(3a+b)) >= 0` AND
--       `theta_k(g; 0)` is decreasing in `k` (as `d_w = n*a + k*(b-a)` increases in `k`),
--       the ground-state block `k = 0` unconditionally dominates ALL `0 <= k <= n` for EVERY `g >= 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm16_qn_all_hamming_weight_dominance` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L328-L342

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm16_qn_all_hamming_weight_dominance (a b : Int) (ha : 0 < a) (hab : a ≤ b) :
    a * b ^ 2 * (3 * a + b) - b * a ^ 2 * (a + 3 * b) = a * b * (b - a) * (b + a) ∧
    0 ≤ a * b * (b - a) * (b + a) := by sorry
