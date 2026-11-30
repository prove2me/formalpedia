-- Prove2me | Theorems.hex_a9.hex_f5.Thm_GroundTheory_Arith_SchemeCoh_ringKrullDim_le_of_isIntegral
-- name    : GroundTheory.Arith.SchemeCoh.ringKrullDim_le_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:06.78663+00:00
-- url     : https://prove2.me/theorems/a9f57963-f412-40cb-9975-ed266fccca34
-- title:
--   Scheme Coh: ring Krull Dim le of is Integral
-- statement:
--   The Scheme Coh construction uses the ring Krull Dim le of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L14-L28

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

theorem GroundTheory.Arith.SchemeCoh.ringKrullDim_le_of_isIntegral {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.IsIntegral A R] (h : Function.Injective (algebraMap A R)) :
    ringKrullDim A ≤ ringKrullDim R := by sorry
