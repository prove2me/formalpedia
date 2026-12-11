-- Prove2me | Theorems.hex_56.hex_8e.Thm_CommutatorMagic_d4_kernel_discriminants_strictly_positive
-- name    : CommutatorMagic.d4_kernel_discriminants_strictly_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:33:03.201282+00:00
-- url     : https://prove2.me/theorems/568e44ec-3d48-5de8-9307-4360d0dc6926
-- title:
--   D4 kernel discriminants strictly positive: Theorem 28: Exact d = 4 Frozen-Crystal, Unitary, and Orthogonal kernels in y = x^2:
-- statement:
--   Theorem 28: Exact d = 4 Frozen-Crystal, Unitary, and Orthogonal kernels in y = x^2:
--       z_4^(inf)(y) = y^2 - 12 y + 1 (Delta = 140 > 0),
--       z_4^U(y)     = y^2 - (48/5) y + 3/5 (25*Delta = 2004 > 0),
--       z_4^O(y)     = y^2 - 8 y + 2/5 (5*Delta = 312 > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CommutatorMagic.d4_kernel_discriminants_strictly_positive` from `src/lean/CommutatorMagic.lean` (`ARR-2026-40E514RJH19R4V2A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-d Polya-Schur Real-Rootedness, the Universal Kaneko-Selberg All-beta Two-Projection Law, Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magi", AIRR.SCIENCE record ARR-2026-40E514RJH19R4V2A, https://airr.science/papers/ARR-2026-40E514RJH19R4V2A/ — src/lean/CommutatorMagic.lean#L339-L347

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem CommutatorMagic.d4_kernel_discriminants_strictly_positive :
    (12 : Int) * 12 - 4 * 1 = 140 ∧
    (48 : Int) * 48 - 4 * 3 * 25 = 2004 ∧
    (8 : Int) * 8 * 5 - 4 * 2 = 312 := by sorry
