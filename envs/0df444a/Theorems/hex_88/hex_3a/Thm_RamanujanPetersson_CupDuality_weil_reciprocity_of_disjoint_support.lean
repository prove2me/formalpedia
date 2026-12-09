-- Prove2me | Theorems.hex_88.hex_3a.Thm_RamanujanPetersson_CupDuality_weil_reciprocity_of_disjoint_support
-- name    : RamanujanPetersson.CupDuality.weil_reciprocity_of_disjoint_support
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:06:00.889773+00:00
-- url     : https://prove2.me/theorems/883ad315-575d-5b31-b395-fd000c2ed484
-- title:
--   Weil reciprocity: $f(\operatorname{div} g) = g(\operatorname{div} f)$ for functions with disjoint divisors on a function field over an algebraically closed field
-- statement:
--   Let $K$ be an algebraically closed field and let $F$ be a function field in one variable over $K$, presented as a finite separable extension of the rational function field $K(x)$. For a place $P$ of $F/K$ and an element $f \in F$ that is a unit at $P$ (neither a zero nor a pole), let $f(P) \in K^\times$ be the value of $f$ at $P$ (the residue class of $f$; the residue field of $P$ is $K$ because $K$ is algebraically closed). For a divisor $D = \sum_P n_P P$ of $F$ whose support contains no zero or pole of $f$, put $f(D) = \prod_P f(P)^{n_P} \in K^\times$.
--
--   **Weil reciprocity.** Let $f, g \in F^\times$ be such that the divisors $\operatorname{div} f$ and $\operatorname{div} g$ have disjoint supports. Then
--   $$f(\operatorname{div} g) = g(\operatorname{div} f).$$
--
--   (For $F = K(x)$, $f = x$ and $g = (x-1)/(x-2)$: $\operatorname{div} f = (0) - (\infty)$ and $\operatorname{div} g = (1) - (2)$, and both sides equal $1/2$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_WeilRec_001`, whose import closure (the published flat curve library `RPLib_F2_001` ... `RPLib_F2_013` and `RPLib_FX_WeilRec_001`) is a library of function fields built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The setting is Mathlib's: `FunctionField K F` (that is, `F` is finite-dimensional over `RatFunc K`), with the algebra structures of `K`, `K[X]` and `RatFunc K` on `F` compatible (the `IsScalarTower` instances), `Algebra.IsSeparable (RatFunc K) F`, and an arbitrary `DecidableEq (RatFunc K)` instance. Since `K` is algebraically closed, hence perfect, every function field over `K` has such a separating element `x`. The objects are: `Places.Place K F` = `HeightOneSpectrum (Rfin K F) ⊕ HeightOneSpectrum (Rinf K F)`, the places of `F/K`, where `Rfin K F` = `FunctionField.ringOfIntegers K F` (the integral closure of `K[X]` in `F`; its height-one primes are the finite places) and `Rinf K F` = the integral closure in `F` of the valuation subring of `RatFunc K` of `RatFunc.inftyValuation` (the places over $x = \infty$); `Places.Divisor K F` = `Places.Place K F →₀ ℤ`; `JacComplete.placeVal P : Valuation F ℤᵐ⁰` = the `HeightOneSpectrum.valuation` of the place `P` (so `placeVal P f ≠ 1` exactly when `f` has a zero or a pole at `P`, for `f ≠ 0`); `PlacesK.div f` = the principal divisor $\sum_P \operatorname{ord}_P(f) \, P$; `CupDuality.evU P f : Kˣ` = the unique `c ≠ 0` in `K` with `placeVal P (f - algebraMap K F c) < 1` (the value $f(P)$; it exists exactly when `f` is a unit at `P`), and `1` when there is no such `c`; `CupDuality.evalD f D : Kˣ` = `D.prod fun P n => evU P f ^ n` $= \prod_P f(P)^{D(P)}$. The hypothesis `hdis` (every zero or pole of `g` is a zero-free, pole-free point of `f`) says that the supports of $\operatorname{div} f$ and $\operatorname{div} g$ are disjoint; under it every value used in $f(\operatorname{div} g)$ and $g(\operatorname{div} f)$ is a genuine value, never the default `1`. The statement is not vacuous: `K = AlgebraicClosure ℚ`, `F = RatFunc K` (with `Algebra.id` and the standard instances), `f = X`, `g = (X - 1)/(X - 2)` satisfy all hypotheses, and there both sides are $1/2 \ne 1$.
-- source:
--   A. Weil's reciprocity law for functions on an algebraic curve; J.-P. Serre, Algebraic Groups and Class Fields (GTM 117), Ch. III (Weil reciprocity); J. H. Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. II, exercises (Weil reciprocity); part W of S4-CurveDuality of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_60.hex_bf.Def_RPLib_FX_WeilRec_001

set_option autoImplicit false

open Polynomial RamanujanPetersson

theorem RamanujanPetersson.CupDuality.weil_reciprocity_of_disjoint_support
    (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F]
    (f g : F) (hf : f ≠ 0) (hg : g ≠ 0)
    (hdis : ∀ P : Places.Place K F, JacComplete.placeVal P g ≠ 1 → JacComplete.placeVal P f = 1) :
    CupDuality.evalD f (PlacesK.div g : Places.Divisor K F) =
      CupDuality.evalD g (PlacesK.div f : Places.Divisor K F) := by
  sorry
