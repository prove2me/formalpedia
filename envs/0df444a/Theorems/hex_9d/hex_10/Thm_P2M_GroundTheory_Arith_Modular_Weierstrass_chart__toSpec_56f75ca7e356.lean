-- Prove2me | Theorems.hex_9d.hex_10.Thm_P2M_GroundTheory_Arith_Modular_Weierstrass_chart__toSpec_56f75ca7e356
-- name    : P2M_GroundTheory_Arith_Modular_Weierstrass_chart__toSpec_56f75ca7e356
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:05:58.591517+00:00
-- url     : https://prove2.me/theorems/9d10140f-34d7-5e5a-9a35-b6c9e3dd270d
-- title:
--   P2 M Ground Theory Arith Modular Weierstrass chart  to Spec 56f75ca7e356: P2 M Ground Theory Arith Modular Weierstrass chart  to Spec 56f75ca7e356
-- statement:
--   The P2 M Ground Theory Arith Modular Weierstrass chart  to Spec 56f75ca7e356 construction uses the P2 M Ground Theory Arith Modular Weierstrass chart  to Spec 56f75ca7e356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L337-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L337-L341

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

theorem P2M_GroundTheory_Arith_Modular_Weierstrass_chart__toSpec_56f75ca7e356 (j : Fin 3) :
    Proj.awayι (homGrading W) (var W j) (var_mem W j) one_pos ≫ toSpec W =
      Spec.map (CommRingCat.ofHom (scalarAway W j)) := by sorry

alias «GroundTheory».«Arith».«Modular».«Weierstrass».«chartι_toSpec» := P2M_GroundTheory_Arith_Modular_Weierstrass_chart__toSpec_56f75ca7e356
