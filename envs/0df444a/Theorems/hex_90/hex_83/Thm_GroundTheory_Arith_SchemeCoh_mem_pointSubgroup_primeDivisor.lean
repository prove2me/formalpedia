-- Prove2me | Theorems.hex_90.hex_83.Thm_GroundTheory_Arith_SchemeCoh_mem_pointSubgroup_primeDivisor
-- name    : GroundTheory.Arith.SchemeCoh.mem_pointSubgroup_primeDivisor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:10.719627+00:00
-- url     : https://prove2.me/theorems/908333b5-4ba2-5024-bf65-307ee7b92f36
-- title:
--   Scheme Coh: mem point Subgroup prime Divisor
-- statement:
--   The Scheme Coh construction uses the mem point Subgroup prime Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L50-L53

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.mem_pointSubgroup_primeDivisor (D : WeilDivisor X) (Z : PrimeDivisor X)
    (f : X.functionField) : f ∈ pointSubgroup D Z.point ↔ f ∈ Z.divisorSubgroup D := by sorry
