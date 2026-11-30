-- Prove2me | Theorems.hex_69.hex_a6.Thm_GroundTheory_Arith_SchemeCoh_mem_pointSubgroup_of_eq_genericPoint
-- name    : GroundTheory.Arith.SchemeCoh.mem_pointSubgroup_of_eq_genericPoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:29:16.6756+00:00
-- url     : https://prove2.me/theorems/69a68f63-ba8d-5af4-bb9e-34172fe988ee
-- title:
--   Scheme Coh: mem point Subgroup of eq generic Point
-- statement:
--   The Scheme Coh construction uses the mem point Subgroup of eq generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L306-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L306-L311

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
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)

theorem GroundTheory.Arith.SchemeCoh.mem_pointSubgroup_of_eq_genericPoint {x : X} (hx : x = genericPoint X) (c : X.functionField) :
    c ∈ pointSubgroup D x := by sorry
