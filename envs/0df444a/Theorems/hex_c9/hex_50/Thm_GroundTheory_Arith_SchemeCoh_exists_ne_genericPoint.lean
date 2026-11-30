-- Prove2me | Theorems.hex_c9.hex_50.Thm_GroundTheory_Arith_SchemeCoh_exists_ne_genericPoint
-- name    : GroundTheory.Arith.SchemeCoh.exists_ne_genericPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:17:23.564573+00:00
-- url     : https://prove2.me/theorems/c950f124-20df-5350-b591-739ae21812d2
-- title:
--   Scheme Coh: exists ne generic Point
-- statement:
--   The Scheme Coh construction uses the exists ne generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L99-L108

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_e4.hex_9d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField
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
variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]

theorem GroundTheory.Arith.SchemeCoh.exists_ne_genericPoint (hX : topologicalKrullDim X = 1) : ∃ x : X, x ≠ genericPoint X := by sorry
