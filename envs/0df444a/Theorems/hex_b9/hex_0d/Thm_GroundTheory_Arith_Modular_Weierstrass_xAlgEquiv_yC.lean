-- Prove2me | Theorems.hex_b9.hex_0d.Thm_GroundTheory_Arith_Modular_Weierstrass_xAlgEquiv_yC
-- name    : GroundTheory.Arith.Modular.Weierstrass.xAlgEquiv_yC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:46:02.201943+00:00
-- url     : https://prove2.me/theorems/b90d2bdb-3927-5046-b415-49d9019399ba
-- title:
--   Weierstrass: x Alg Equiv y C
-- statement:
--   The Weierstrass construction uses the x Alg Equiv y C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassXRing.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassXRing.lean#L111-L113

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_0e.hex_2a.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassXRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
open Polynomial Polynomial.Bivariate
open GroundTheory.Arith.Modular.Weierstrass
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Modular.Weierstrass.xAlgEquiv_yC : xAlgEquiv W (yC W) = AdjoinRoot.of (xPolynomial W) X := by sorry
