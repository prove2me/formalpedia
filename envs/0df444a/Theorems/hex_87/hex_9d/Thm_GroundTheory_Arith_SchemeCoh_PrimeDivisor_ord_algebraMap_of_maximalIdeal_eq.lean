-- Prove2me | Theorems.hex_87.hex_9d.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_ord_algebraMap_of_maximalIdeal_eq
-- name    : GroundTheory.Arith.SchemeCoh.PrimeDivisor.ord_algebraMap_of_maximalIdeal_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:17:56.811959+00:00
-- url     : https://prove2.me/theorems/879dddf8-d497-492e-96c5-3e23c90aedb3
-- title:
--   Prime Divisor: ord algebra Map of maximal Ideal eq
-- statement:
--   The Prime Divisor construction uses the ord algebra Map of maximal Ideal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L30-L40

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.PrimeDivisor
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.PrimeDivisor.ord_algebraMap_of_maximalIdeal_eq (x : PrimeDivisor X) {a : X.presheaf.stalk x.point}
    (ha : IsLocalRing.maximalIdeal (X.presheaf.stalk x.point) = Ideal.span {a}) :
    x.ord (algebraMap _ X.functionField a) = 1 := by sorry
