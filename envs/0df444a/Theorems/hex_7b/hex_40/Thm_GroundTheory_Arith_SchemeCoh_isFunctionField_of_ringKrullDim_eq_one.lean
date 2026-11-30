-- Prove2me | Theorems.hex_7b.hex_40.Thm_GroundTheory_Arith_SchemeCoh_isFunctionField_of_ringKrullDim_eq_one
-- name    : GroundTheory.Arith.SchemeCoh.isFunctionField_of_ringKrullDim_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:45:55.966308+00:00
-- url     : https://prove2.me/theorems/7b40a8ab-62a5-4e6a-b95a-4f9b7360c252
-- title:
--   Scheme Coh: is Function Field of ring Krull Dim eq one
-- statement:
--   The Scheme Coh construction uses the is Function Field of ring Krull Dim eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L72-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L72-L91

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
variable (k R K : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K]
  [IsScalarTower k R K]

theorem GroundTheory.Arith.SchemeCoh.isFunctionField_of_ringKrullDim_eq_one (hR : ringKrullDim R = 1) :
    GroundTheory.FunctionField.IsFunctionField k K := by sorry
