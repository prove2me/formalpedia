-- Prove2me | Theorems.hex_c4.hex_e0.Thm_SphereOddDegree_singularPrismOperator
-- name    : SphereOddDegree.singularPrismOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:02.957768+00:00
-- url     : https://prove2.me/theorems/c4e04b91-6397-5a05-b531-b07cb1ff418e
-- title:
--   Sphere Odd Degree: singular Prism Operator
-- statement:
--   **The singular prism operator, discharged.** The hypothesis
--   `SingularPrismOperator` (isolated in `HomotopyInvariance.lean`) holds: it is
--   witnessed by `singularChainHomotopyOfHomotopy`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L30-L31
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L30-L31

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularPrismOperator : SingularPrismOperator := by sorry
