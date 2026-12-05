-- Prove2me | Theorems.hex_b4.hex_fb.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientExtension_bijective_in_proper_curve_model
-- name    : WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_bijective_in_proper_curve_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:50:51.385154+00:00
-- url     : https://prove2.me/theorems/b4fb1234-e119-57b4-b4db-9f366a29c72d
-- title:
--   The coefficient extension $F\otimes H^2_c(X,\mu_n)\to H^2_c(X,F(1))$ is bijective for a curve
-- statement:
--   Let $K$ be algebraically closed, $j:X\to P$ an open immersion with $p:P\to\operatorname{Spec}K$ proper and $\dim X\le1$, $n$ invertible in $K$, and $F$ an abelian group. The coefficient extension $F\otimes_{\mathbb Z}H^2(P,j_!\mu_n)\to H^2(P,j_!(F\otimes\mu_n))$ (`coefficientExtension j n F`, with $F\otimes\mu_n$ the sheaf `coefficientTwist`) is bijective.
--   For an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.4, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open scoped TensorProduct

theorem WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_bijective_in_proper_curve_model
    {K : Type} [Field K] [IsAlgClosed K] {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hDim : topologicalKrullDim X ≤ 1) (n : ℕ) (hn : (n : K) ≠ 0)
    (F : Type 1) [AddCommGroup F] :
    Function.Bijective (coefficientExtension j n F) := by sorry
