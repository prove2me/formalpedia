-- Prove2me | Theorems.hex_89.hex_4f.Thm_DephasingAugmentedBsm_thm03_zeno_inverse_square_decay
-- name    : DephasingAugmentedBsm.thm03_zeno_inverse_square_decay
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:02:05.195914+00:00
-- url     : https://prove2.me/theorems/894f817e-871c-5c97-b232-a7b42f20fda7
-- title:
--   Thm03 zeno inverse square decay: Theorem 03 (Quantitative O(gamma_min^{-2}) Zeno Decay for Arbitrary Non-Uniform Local Dephasing):
-- statement:
--   Theorem 03 (Quantitative O(gamma_min^{-2}) Zeno Decay for Arbitrary Non-Uniform Local Dephasing):
--       For ANY non-uniform local dephasing rates `gm, gw >= gmin > 0` (`rw >= 0`, `rm >= 0`, `N >= 2`)
--       and ANY `kap` (including `kap > dw`!) with `4 * (kap - dw) <= gmin` (cleared: `4 * kap <= 4 * dw + gmin`),
--       we have `2 * psi >= 5 * gmin^2 > 0` and `2 * phi >= gmin^2 > 0`.
--       Consequently, for `psi_min = (5/2)*gmin^2` and `phi >= (1/2)*gmin^2`,
--       `theta_w(R, gamma; kap) < 1 / phi <= 2 / gmin^2 = O(gmin^{-2}) -> 0` unconditionally
--       for all `kap <= k_cl(R)` once `gmin >= 4 * max_w (k_cl(R) - dw)_+`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm03_zeno_inverse_square_decay` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L83-L117

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm03_zeno_inverse_square_decay
    (rw rm dw gm gw gmin kap : Int)
    (hrw : 0 ≤ rw) (hrm : 0 ≤ rm) (hgmin : 0 < gmin) (hgm : gmin ≤ gm) (hgw : gmin ≤ gw)
    (hkap : 4 * kap ≤ 4 * dw + gmin) :
    let psi := rm + gm * (gm + 2 * gw + 2 * dw - 2 * kap)
    let phi := rw + gw * (gw + 2 * dw - 2 * kap)
    5 * (gmin * gmin) ≤ 2 * psi ∧ gmin * gmin ≤ 2 * phi ∧ 0 < 2 * psi ∧ 0 < 2 * phi := by sorry
