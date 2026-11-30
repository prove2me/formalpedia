-- Prove2me | Theorems.hex_7f.hex_77.Thm_GroundTheory_Arith_Modular_Weierstrass_awayEquiv_apply
-- name    : GroundTheory.Arith.Modular.Weierstrass.awayEquiv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:47:08.400825+00:00
-- url     : https://prove2.me/theorems/7f7721fe-e23d-5f72-851a-7671f18dc9a6
-- title:
--   Weierstrass: away Equiv apply
-- statement:
--   The Weierstrass construction uses the away Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassChartIso.lean#L78-L81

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
variable {j : Fin 3} {T : Type u} [CommRing T] (ψ : MvPolynomial (Fin 3) R →+* T)
  (hψ1 : ψ (X j) = 1) (hψF : ψ W.toProjective.polynomial = 0)

theorem GroundTheory.Arith.Modular.Weierstrass.awayEquiv_apply (hsurj : Function.Surjective ψ)
    (θ : T →+* Away (homGrading W) (var W j))
    (hθ : ∀ P, (θ (ψ P)).val = scale (π W) j P) (z : Away (homGrading W) (var W j)) :
    awayEquiv W ψ hψ1 hψF hsurj θ hθ z = awayTo W ψ hψ1 hψF z := by sorry
