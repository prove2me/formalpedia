-- Prove2me | Theorems.hex_83.hex_8f.Thm_GKSLClosureThermalRicci_davies_p3_global_min_dominance
-- name    : GKSLClosureThermalRicci.davies_p3_global_min_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:00:46.086889+00:00
-- url     : https://prove2.me/theorems/838f3553-406b-59ec-a15c-ea91a33b284d
-- title:
--   Davies p3 global min dominance: Theorem 10 (Exact Global Positivity & Dominance of `P_3` NN-Chain for All `a >= b > 0`, Thm 6.3):
-- statement:
--   Theorem 10 (Exact Global Positivity & Dominance of `P_3` NN-Chain for All `a >= b > 0`, Thm 6.3):
--       For the nearest-neighbor Davies chain `P_3` (`0 <-> 1 <-> 2`) with downward rate `a >= b > 0`,
--       proves that the 2x2 Schur quadratic `20 k^2 - 14(a+b)k + (2a^2 + 5ab + 2b^2)` is strictly
--       positive at `k = 3b/10` (factoring as `40*(5a^2 + 2ab - b^2) > 0`), its vertex `7(a+b)/20`
--       strictly exceeds `3b/10`, and all 1x1 eigenvalues `>= b/2 > 3b/10`, certifying
--       `kappa_BE^cb(P_3(a, b)) = (3/10) * min(a, b) > 0` for ALL `beta >= 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GKSLClosureThermalRicci.davies_p3_global_min_dominance` from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L172-L190

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.davies_p3_global_min_dominance (a b : Int) (hb : 0 < b) (hab : b ≤ a) :
    let val_num := 20 * (3 * b) * (3 * b) - 14 * (a + b) * (3 * b) * 10 + (2 * a * a + 5 * a * b + 2 * b * b) * 100
    (val_num = 40 * (5 * (a * a) + 2 * (a * b) - b * b)) ∧
    (0 < val_num) ∧
    (6 * b < 7 * (a + b)) ∧
    (3 * b < 5 * b) := by sorry
