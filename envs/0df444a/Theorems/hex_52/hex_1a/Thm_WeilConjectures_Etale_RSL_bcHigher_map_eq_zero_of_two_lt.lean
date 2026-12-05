-- Prove2me | Theorems.hex_52.hex_1a.Thm_WeilConjectures_Etale_RSL_bcHigher_map_eq_zero_of_two_lt
-- name    : WeilConjectures.Etale.RSL.bcHigher_map_eq_zero_of_two_lt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:30.188832+00:00
-- url     : https://prove2.me/theorems/521ac70f-e93f-5430-8c61-bfb7a41d410e
-- title:
--   Vanishing of $R^qf'_!$ for $q>2$ on a relative curve
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. Let $K$ be perfect with $\ell\neq 0$ in $K$, $\varphi:B\to C$ with $C$ a finitely generated $K$-algebra, and $f:F\to G$ a morphism of abelian sheaves on $W_C$ with $G$ killed by a power of $\ell$. Then $R^qf'_!(f)=0$ for every $q>2$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.3.6, PDF p. 235. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.P1Proper.ElemFib WeilConjectures.PoincareDuality.FundSucc

theorem WeilConjectures.Etale.RSL.bcHigher_map_eq_zero_of_two_lt (ℓ : ℕ) {K : Type} [Field K]
    [PerfectField K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {C : Type} [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (φ : B →+* C) {F G : SmallEtaleAbelianSheaf (bcW D e φ)}
    (f : F ⟶ G) (hG : ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) (q : ℕ) (hq : 2 < q) :
    (bcHigher D e φ q).map f = 0 := by sorry
