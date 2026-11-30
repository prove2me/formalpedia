-- Prove2me | Theorems.hex_a7.hex_22.Thm_GroundTheory_Arith_SchemeCoh_isClosed_singleton_of_ne
-- name    : GroundTheory.Arith.SchemeCoh.isClosed_singleton_of_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:46:04.72079+00:00
-- url     : https://prove2.me/theorems/a722fe4e-348c-40b6-82cf-c8c236edd285
-- title:
--   Scheme Coh: is Closed singleton of ne
-- statement:
--   The Scheme Coh construction uses the is Closed singleton of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveBase.lean#L87-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveBase.lean#L87-L99

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X]

theorem GroundTheory.Arith.SchemeCoh.isClosed_singleton_of_ne (hX : topologicalKrullDim X ≤ 1) {x : X}
    (hx : x ≠ genericPoint X) : IsClosed ({x} : Set X) := by sorry
