-- Prove2me | Theorems.hex_ab.hex_fb.Thm_WeilConjectures_Curve_pushforwardAlong_frobAlg
-- name    : WeilConjectures.Curve.pushforwardAlong_frobAlg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:52:20.28293+00:00
-- url     : https://prove2.me/theorems/abfbd2f4-00b4-5629-8a31-8419727e8f72
-- title:
--   Under the hypotheses stated below, pushforward of divisors of a function field along the linearized Frobenius twist of a semilinear automorphism is the inverse of transport of divisors
-- statement:
--   Let $K$ and $F$ be fields with $F$ a $K$-algebra, $p$ a prime number, and suppose that $K$ and $F$ have characteristic $p$, that $K$ is a perfect ring of characteristic $p$ and is algebraically closed, and that $F$ is a curve over $K$ (`IsCurveOver K F`). Let $e$ be a natural number and $\psi$ a ring automorphism of $F$ such that $\psi(a)=\varphi^{-e}(a)$ for all $a\in K$, where $\varphi$ is the Frobenius of $K$. Let $D$ be a divisor of $F$ over $K$.
--
--   Then the pushforward of $D$ along the $K$-algebra endomorphism `frobAlg p e ψ hψ` of $F$ (which is integral by `isIntegral_frobAlg`) equals the image of $D$ under the inverse of the transport of divisors `divTransport` attached to $\varphi^{-e}$ and $\psi$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_88.hex_af.Def_WeilConjectures_Curve_FrobPushforward
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
set_option autoImplicit false

open AlgebraicCurve
open WeilConjectures.Curve
variable {K F : Type*} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p]
  [CharP F p] [PerfectRing K p] (e : ℕ) (ψ : F ≃+* F)
  (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K F ((iterateFrobeniusEquiv K p e).symm a))
variable [IsAlgClosed K] [IsCurveOver K F]

theorem WeilConjectures.Curve.pushforwardAlong_frobAlg (D : Divisor K F) :
    Divisor.pushforwardAlong (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ) D =
      (WeilConjectures.Curve.divTransport (iterateFrobeniusEquiv K p e).symm ψ hψ).symm D := by sorry
