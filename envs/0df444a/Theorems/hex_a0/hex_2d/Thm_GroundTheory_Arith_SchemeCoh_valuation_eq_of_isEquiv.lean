-- Prove2me | Theorems.hex_a0.hex_2d.Thm_GroundTheory_Arith_SchemeCoh_valuation_eq_of_isEquiv
-- name    : GroundTheory.Arith.SchemeCoh.valuation_eq_of_isEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:13.576258+00:00
-- url     : https://prove2.me/theorems/a02d6c46-50ec-52ff-b0bf-9deab89051c0
-- title:
--   Scheme Coh: valuation eq of is Equiv
-- statement:
--   The Scheme Coh construction uses the valuation eq of is Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurvePlaces.lean#L16-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurvePlaces.lean#L16-L73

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

theorem GroundTheory.Arith.SchemeCoh.valuation_eq_of_isEquiv {K : Type*} [Field K] {v w : Valuation K ℤᵐ⁰}
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) : v = w := by sorry
