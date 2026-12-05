-- Prove2me | Theorems.hex_71.hex_4d.Thm_WeilConjectures_Etale_RSStrict_constructible_neighbourhood_refinement
-- name    : WeilConjectures.Etale.RSStrict.constructible_neighbourhood_refinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:21.194424+00:00
-- url     : https://prove2.me/theorems/714db4fe-df86-56f2-8b14-3fa0d0263c0e
-- title:
--   Refinement of an étale neighbourhood with constructible direct images
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, $W$ and $W_0$ affine, $s:\operatorname{Spec}K\to\operatorname{Spec}B$, $a:\operatorname{Spec}K\to W_{0,\mathcal O^{sh}}$ a geometric point and $N$ an étale neighbourhood of $a$. Write $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$. There is an affine étale neighbourhood $n':N'\to W_{0,\mathcal O^{sh}}$ of $a$ mapping to $N$ such that, for every $q$, $R^qf'_!\Lambda_{J\circ n'}$ and $R^qf'_!\Lambda_J$ are constructible torsion sheaves, and $R^qf'_!(\Lambda_{J\circ n'}\to\Lambda_J)=0$ for $q>2$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.3.6, PDF p. 235. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 71.5 (tag 095G), p. 118. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures WeilConjectures.Etale WeilConjectures.P1Proper
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.RSStrict.constructible_neighbourhood_refinement (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (s : Spec (.of K) ⟶ Spec (.of B)) (ν : ℕ)
    (a : Spec (.of K) ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) (N : Nbhd a) :
    let φ := algebraMap B (OSh s)
    ∃ N' : ANbhd a, Nonempty (N'.1 ⟶ N) ∧
      ∀ q : ℕ, IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ (N'.1.1.hom ≫ bcJ₀ D e j₀ φ) ν)) ∧
      IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ (bcJ₀ D e j₀ φ) ν)) ∧
      (2 < q → (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) N'.1.1.hom ν) = 0) := by sorry
