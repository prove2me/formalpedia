-- Prove2me | Theorems.hex_b0.hex_39.Thm_P2M_SphereOddDegree_isZero_singularHomology__disk_edf6e450d6ba
-- name    : P2M_SphereOddDegree_isZero_singularHomology__disk_edf6e450d6ba
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:25.160587+00:00
-- url     : https://prove2.me/theorems/b039e903-0356-537f-bbc9-ad2d40fb3e22
-- title:
--   P2 M Sphere Odd Degree is Zero singular Homology  disk edf6e450d6ba: P2 M Sphere Odd Degree is Zero singular Homology  disk edf6e450d6ba
-- statement:
--   **Homology of the disk.** For `k ≥ 1`, `Hₖ(Dⁿ⁺¹; ℤ) = 0`, since the disk is
--   contractible.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/BallBoundaryLES.lean#L84-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/BallBoundaryLES.lean#L84-L86

import Definitions.hex_70.hex_75.Def_NRR_OddSphereDegree_ReducedToUnreducedSphereTopHomology
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem P2M_SphereOddDegree_isZero_singularHomology__disk_edf6e450d6ba (k n : ℕ) (hk : 1 ≤ k) :
    IsZero ((singularHomologyℤ k).obj (TopCat.of (Disk n))) := by sorry

alias «SphereOddDegree».«isZero_singularHomologyℤ_disk» := P2M_SphereOddDegree_isZero_singularHomology__disk_edf6e450d6ba
