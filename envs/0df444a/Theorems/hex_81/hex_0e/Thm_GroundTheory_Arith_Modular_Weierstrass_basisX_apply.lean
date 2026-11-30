-- Prove2me | Theorems.hex_81.hex_0e.Thm_GroundTheory_Arith_Modular_Weierstrass_basisX_apply
-- name    : GroundTheory.Arith.Modular.Weierstrass.basisX_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:46:00.180003+00:00
-- url     : https://prove2.me/theorems/810e03ec-10ab-5151-b046-8775d6e092e7
-- title:
--   Weierstrass: basis X apply
-- statement:
--   The Weierstrass construction uses the basis X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassXRing.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassXRing.lean#L122-L124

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
variable [Nontrivial R]

theorem GroundTheory.Arith.Modular.Weierstrass.basisX_apply (i : Fin 3) : basisX W i = AdjoinRoot.root (xPolynomial W) ^ (i : ℕ) := by sorry
