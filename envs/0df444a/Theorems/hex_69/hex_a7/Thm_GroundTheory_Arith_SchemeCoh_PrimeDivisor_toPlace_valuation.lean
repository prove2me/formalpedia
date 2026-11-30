-- Prove2me | Theorems.hex_69.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_toPlace_valuation
-- name    : GroundTheory.Arith.SchemeCoh.PrimeDivisor.toPlace_valuation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:00.867118+00:00
-- url     : https://prove2.me/theorems/69a70486-4172-5c0c-98de-4c42272921e4
-- title:
--   Prime Divisor: to Place valuation
-- statement:
--   The Prime Divisor construction uses the to Place valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurvePlaces.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurvePlaces.lean#L117-L120

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_f5.hex_f3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurvePlaces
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
open scoped WithZero
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormalScheme X]
open GroundTheory.Arith.SchemeCoh.PrimeDivisor
variable [IsFunctionField k X.functionField]

theorem GroundTheory.Arith.SchemeCoh.PrimeDivisor.toPlace_valuation (Z : PrimeDivisor X) : (Z.toPlace (k := k)).valuation = Z.valuation := by sorry
