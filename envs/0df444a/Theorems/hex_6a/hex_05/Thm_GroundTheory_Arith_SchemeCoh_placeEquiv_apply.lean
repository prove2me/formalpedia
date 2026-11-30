-- Prove2me | Theorems.hex_6a.hex_05.Thm_GroundTheory_Arith_SchemeCoh_placeEquiv_apply
-- name    : GroundTheory.Arith.SchemeCoh.placeEquiv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:44.903936+00:00
-- url     : https://prove2.me/theorems/6a0571b8-e861-48a6-8967-1575b7d91385
-- title:
--   Scheme Coh: place Equiv apply
-- statement:
--   The Scheme Coh construction uses the place Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurvePlaces.lean#L361-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurvePlaces.lean#L361-L362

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
variable [IsProper (X ↘ Spec (.of k))]

theorem GroundTheory.Arith.SchemeCoh.placeEquiv_apply (hX : topologicalKrullDim X ≤ 1) (Z : PrimeDivisor X) :
    placeEquiv (k := k) hX Z = Z.toPlace := by sorry

attribute [defeq] GroundTheory.Arith.SchemeCoh.placeEquiv_apply
