-- Prove2me | Theorems.hex_aa.hex_83.Thm_WeilConjectures_Etale_relStep_of_chart
-- name    : WeilConjectures.Etale.relStep_of_chart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:17.64349+00:00
-- url     : https://prove2.me/theorems/aa83ff09-ecb3-52a2-9fdf-4148011a5c9a
-- title:
--   The relative step for an elementary fibration with an étale chart
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$).
--
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, $e:W\to X$ an open immersion with $W$ affine and an étale $u:W\to\mathbb A^1_B$ with $f\circ e=\mathrm{pr}\circ u$ and $\pi\circ e=u$ followed by $\mathbb A^1_B\subset\mathbb P^1_B$, $j_0:W_0\to W$ étale with $W_0$ affine, and $w_0\in W_0$ a closed point. Then the relative step holds at $w_0$ (`RelStepConclusion`): there are an étale ring map $B\to B'$, an affine $U_2$ with an étale $j_2:U_2\to W_{0,B'}$ and a point over $w_0$ such that, with $J:W_{0,B'}\to W_{B'}$, $R^qf'_!(\Lambda_{J\circ j_2}\to\Lambda_J)=0$ for $q\neq 2$ and, for $q=2$, it factors through the constant sheaf $\Lambda$ on $\operatorname{Spec}B'$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the key step for relative curves: first over a strictly henselian base (« To begin with … »), then the factorization over $\Lambda_S$ by the base change theorem, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine

theorem WeilConjectures.Etale.relStep_of_chart (ℓ : ℕ) [Fact ℓ.Prime]
    {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] (hℓ : (ℓ : K) ≠ 0) [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u]
    (hu : e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))
    (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (ν : ℕ) (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) :
    RelStepConclusion ℓ D e j₀ ν w₀ := by sorry
