-- Prove2me | Theorems.hex_9e.hex_31.Thm_GroundTheory_Arith_Modular_Weierstrass_chartYEquiv_scalarAway
-- name    : GroundTheory.Arith.Modular.Weierstrass.chartYEquiv_scalarAway
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:46:06.653195+00:00
-- url     : https://prove2.me/theorems/9e312fb4-2f9e-5610-a632-2872a537c857
-- title:
--   Weierstrass: chart YEquiv scalar Away
-- statement:
--   The Weierstrass construction uses the chart YEquiv scalar Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L333-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L333-L335

import Mathlib
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
import Definitions.hex_07.hex_72.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassChartIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Modular.Weierstrass.chartYEquiv_scalarAway (r : R) : chartYEquiv W (scalarAway W 1 r) = algebraMap R _ r := by sorry
