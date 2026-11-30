-- Prove2me | Theorems.hex_86.hex_99.Thm_GroundTheory_Arith_Modular_Weierstrass_infToOverlap_zI
-- name    : GroundTheory.Arith.Modular.Weierstrass.infToOverlap_zI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:45:43.02718+00:00
-- url     : https://prove2.me/theorems/86991a10-8ff6-42f7-b349-0ce7fafb6152
-- title:
--   Weierstrass: inf To Overlap z I
-- statement:
--   The Weierstrass construction uses the inf To Overlap z I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassCharts.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassCharts.lean#L94-L97

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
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

theorem GroundTheory.Arith.Modular.Weierstrass.infToOverlap_zI : infToOverlap W (zI W) = yInv W := by sorry
