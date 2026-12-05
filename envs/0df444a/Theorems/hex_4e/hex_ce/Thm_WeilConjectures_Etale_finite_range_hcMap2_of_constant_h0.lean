-- Prove2me | Theorems.hex_4e.hex_ce.Thm_WeilConjectures_Etale_finite_range_hcMap2_of_constant_h0
-- name    : WeilConjectures.Etale.finite_range_hcMap2_of_constant_h0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:23.682812+00:00
-- url     : https://prove2.me/theorems/4ece6978-edc7-5f1a-8a4e-4e01d26b8b28
-- title:
--   Bound on the image in $H^2_c$ when $H^0$ becomes constant
-- statement:
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $g:\bar X\to\operatorname{Spec}K$ proper and $i:Z\to\bar X$ a closed immersion whose open complement $X=\bar X\setminus Z$ (with inclusion $\bar\jmath$) is smooth of relative dimension $1$ over $K$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$. Let $V$ be affine with an étale $j:V\to X$ and $h:W\to V$ étale. Assume every element of $H^0(V,\Lambda)$ pulls back to $W$ as the pullback of an element of $H^0(\operatorname{Spec}K,\Lambda)$. Then the image of $H^2\big(\bar X,\bar\jmath_!\Lambda_{j\circ h}\big)\to H^2\big(\bar X,\bar\jmath_!\Lambda_j\big)$ is finite with at most $\ell^{\nu+1}$ elements.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Theorem 2.9 (trace and duality for curves), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.finite_range_hcMap2_of_constant_h0
    (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [SmoothOfRelativeDimension 1 (jCompl i ≫ g)]
    {V W : Scheme.{0}} [IsAffine V] (j : V ⟶ (openCompl i).toScheme) [Etale j]
    (h : W ⟶ V) [Etale h] (ν : ℕ)
    (hE : ∀ z : Hfin ℓ V ν 0,
      ∃ c : Hfin ℓ (Spec (.of K)) ν 0,
        pullbackFin ℓ h ν 0 z = pullbackFin ℓ (h ≫ j ≫ jCompl i ≫ g) ν 0 c) :
    Finite (Set.range (hcMap i (shriekGenMap ℓ j h ν) 2)) ∧
      Nat.card (Set.range (hcMap i (shriekGenMap ℓ j h ν) 2)) ≤ ℓ ^ (ν + 1) := by sorry
