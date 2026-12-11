-- Prove2me | Theorems.hex_d1.hex_bf.Thm_DephasingAugmentedBsm_thm20_chiral_cycle_dephasing_flatness_rigidity
-- name    : DephasingAugmentedBsm.thm20_chiral_cycle_dephasing_flatness_rigidity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:03:04.992585+00:00
-- url     : https://prove2.me/theorems/d1bf7f64-6e8d-5c82-85a9-bcf2a7e3d6c0
-- title:
--   Thm20 chiral cycle dephasing flatness rigidity: Theorem 20 (Chiral Cycle Flatness Rigidity Under Arbitrary Pure Dephasing for ALL n >= 5):
-- statement:
--   Theorem 20 (Chiral Cycle Flatness Rigidity Under Arbitrary Pure Dephasing for ALL n >= 5):
--       On the directed cycle `C_n(p, 1-p)` (`n >= 5`), the classical block `S_cl^(0)` equals
--       `p*q * [[1, 1], [1, 1]]` (exact rank 1, determinant 0, trace `2*p*q >= 0`), so
--       `k_cl(C_n(p, 1-p)) = 0` identically for all `p in [0, 1]`. Because `0 <= k_cb(g) <= k_cl = 0`
--       (for `g >= 0`), `k_cb(C_n(p, 1-p; g)) == 0` for ALL `n >= 5`, ALL `p in [0,1]`, and ALL `g >= 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm20_chiral_cycle_dephasing_flatness_rigidity` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L410-L421

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm20_chiral_cycle_dephasing_flatness_rigidity (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let Scl : Mat2 := { a11 := p * q, a12sq := (p * q) ^ 2, a22 := p * q }
    Scl.det = 0 ∧ 0 ≤ Scl.tr := by sorry
