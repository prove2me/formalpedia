-- Prove2me | Theorems.hex_d8.hex_40.Thm_WeilConjectures_Etale_hcMap_shriekGenMap_eq_zero_of_restriction_integral
-- name    : WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction_integral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:28.380441+00:00
-- url     : https://prove2.me/theorems/d840acb8-58eb-5ba1-8b1a-f71bf68ea014
-- title:
--   Vanishing of compactly supported generator maps in degrees below two, integral case
-- statement:
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $g:\bar X\to\operatorname{Spec}K$ proper and $i:Z\to\bar X$ a closed immersion whose open complement $X=\bar X\setminus Z$ (with inclusion $\bar\jmath$) is smooth of relative dimension $1$ over $K$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$. Let $V$ be integral and affine with an étale $j:V\to X$ and $h:W\to V$ étale. If $H^s(V,\Lambda)\to H^s(W,\Lambda)$ is zero for $s=1,2$, then $H^q(\bar X,\bar\jmath_!\Lambda_{jh})\to H^q(\bar X,\bar\jmath_!\Lambda_j)$ is zero for every $q<2$.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction_integral
    (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g] (i : Zc ⟶ Xb) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (jCompl i ≫ g)] {V W : Scheme.{0}} [IsIntegral V] [IsAffine V]
    (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (h : W ⟶ V)
    [AlgebraicGeometry.Etale h] (ν : ℕ)
    (hE : ∀ s, 1 ≤ s → s ≤ 2 → ∀ z : Hfin ℓ V ν s, pullbackFin ℓ h ν s z = 0) :
    ∀ q < 2, hcMap i (shriekGenMap ℓ j h ν) q = 0 := by sorry
