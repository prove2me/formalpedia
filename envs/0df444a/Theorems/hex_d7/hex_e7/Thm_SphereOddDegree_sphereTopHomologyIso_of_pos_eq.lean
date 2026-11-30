-- Prove2me | Theorems.hex_d7.hex_e7.Thm_SphereOddDegree_sphereTopHomologyIso_of_pos_eq
-- name    : SphereOddDegree.sphereTopHomologyIso_of_pos_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:20:29.122075+00:00
-- url     : https://prove2.me/theorems/d7e77029-3784-566c-b818-784a34fedeb7
-- title:
--   Sphere Odd Degree: sphere Top Homology Iso of pos eq
-- statement:
--   The Sphere Odd Degree construction uses the sphere Top Homology Iso of pos eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereOrientationPosFromMV.lean#L65-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereOrientationPosFromMV.lean#L65-L67

import Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.sphereTopHomologyIso_of_pos_eq (n : ℕ) (hn : 1 ≤ n) :
    sphereTopHomologyIso_of_pos n hn =
      sphereTopHomologyIso_unconditional n hn := by sorry

attribute [defeq] SphereOddDegree.sphereTopHomologyIso_of_pos_eq
