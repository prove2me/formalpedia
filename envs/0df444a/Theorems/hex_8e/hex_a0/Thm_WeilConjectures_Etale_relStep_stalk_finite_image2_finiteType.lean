-- Prove2me | Theorems.hex_8e.hex_a0.Thm_WeilConjectures_Etale_relStep_stalk_finite_image2_finiteType
-- name    : WeilConjectures.Etale.relStep_stalk_finite_image2_finiteType
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:56.057967+00:00
-- url     : https://prove2.me/theorems/8ea0a26d-bf21-51e4-afba-4d71cc1f8a08
-- title:
--   Bound on the degree-two stalk image over a finitely generated base
-- statement:
--   An elementary fibration datum $D$ over a finitely generated algebra $B$ over a perfect field $K$, $\ell$ invertible in $B$, consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$.
--
--   Let $a:W\to X$ be an open immersion with $W$ affine and $W\to\operatorname{Spec}B$ smooth of relative dimension $1$, $J:V\to W$ and $h:U\to V$ étale with $V$, $U$ affine, and $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ with $\Omega$ algebraically closed and every element of $\Omega$ is a root of a nonzero polynomial with coefficients in (the image of) $B$. If every element of $H^0$ of the geometric fibre $V_s$ pulls back to $U_s$ as a constant, then the stalk at $s$ of $R^2f_*a_!(\Lambda_{J\circ h}\to\Lambda_J)$ has finite image with at most $\ell^{\nu+1}$ elements.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7, p. 91 (PDF p. 107). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Theorem 2.9 (trace and duality for curves), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.relStep_stalk_finite_image2_finiteType
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B)
    {W V U : Scheme.{0}} (a : W ⟶ D.X) [IsOpenImmersion a]
    [SmoothOfRelativeDimension 1 (a ≫ D.f)] [IsAffine W]
    (J : V ⟶ W) [Etale J] [IsAffine V] (h : U ⟶ V) [Etale h] [IsAffine U]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (hs : ∀ y : Ω, ∃ p : Polynomial B, p.map (Spec.preimage s).hom ≠ 0 ∧
      (p.map (Spec.preimage s).hom).eval y = 0) (ν : ℕ) :
    let v := pullback.fst D.f s
    let as := pullback.snd a v
    let Js := pullback.snd J (pullback.fst a v)
    let hs' := pullback.snd h (pullback.fst J (pullback.fst a v))
    let m := (Scheme.pointSmallEtale s).sheafFiber.map
      ((RfShriek.higher a D.f 2).map (shriekGenMap ℓ J h ν))
    (∀ z : Hfin ℓ (pullback J (pullback.fst a v)) ν 0, ∃ c : Hfin ℓ (Spec (.of Ω)) ν 0,
      pullbackFin ℓ hs' ν 0 z = pullbackFin ℓ (hs' ≫ Js ≫ as ≫ pullback.snd D.f s) ν 0 c) →
      Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1) := by sorry
