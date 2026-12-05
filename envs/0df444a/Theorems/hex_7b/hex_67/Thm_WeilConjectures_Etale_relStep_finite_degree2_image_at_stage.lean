-- Prove2me | Theorems.hex_7b.hex_67.Thm_WeilConjectures_Etale_relStep_finite_degree2_image_at_stage
-- name    : WeilConjectures.Etale.relStep_finite_degree2_image_at_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:40:56.062531+00:00
-- url     : https://prove2.me/theorems/7b676f62-c234-54f2-b590-7909c3929e43
-- title:
--   Bound on the degree-two stalk image at a stage
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$. $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$.
--
--   Let $K$ be perfect, $B$ a finitely generated $K$-algebra with $\ell$ invertible, $W$ affine with $W\to\operatorname{Spec}B$ smooth of relative dimension $1$, $j_0:W_0\to W$ étale with $W_0$ affine, $l\in I_0$, $x\in\operatorname{Spec}\mathcal O^{sh}$, $T_l$ the geometric point $\operatorname{Spec}\overline{\kappa(x)}\to\operatorname{Spec}\mathcal O^{sh}\to\operatorname{Spec}B_l$, and $g:V\to W_{0,B_l}$ étale with $V$ affine. If every element of $H^0$ of the fibre of $W_{0,B_l}$ at $T_l$ pulls back to the fibre of $V$ as a constant, then the stalk at $T_l$ of $R^2f_{B_l!}(\Lambda_{J_l\circ g}\to\Lambda_{J_l})$ has finite image with at most $\ell^{\nu+1}$ elements ($J_l:W_{0,B_l}\to W_{B_l}$).
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7, p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.relStep_finite_degree2_image_at_stage
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B))
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    [SmoothOfRelativeDimension 1 (e ≫ D.f)] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [Etale j₀] [IsAffine W₀] {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (l : I₀ s) (x : Spec (OSh s))
    {V : Scheme.{0}} [IsAffine V] (vJ : V ⟶ bcW₀ D e j₀ (RSL.phi s l)) [Etale vJ]
    (ν : ℕ) :
    let φ := algebraMap B (OSh s)
    let φl := RSL.phi s l
    let σl := Spec.map (CommRingCat.ofHom φl)
    let t := algPt (Spec (OSh s)) x
    let TL := t ≫ Spec.map (RSL.psi s l)
    let pL := pullback.snd D.f σl
    let v := pullback.fst pL TL
    let as := pullback.snd (bcE D e φl) v
    let JL := bcJ₀ D e j₀ φl
    let Js := pullback.snd JL (pullback.fst (bcE D e φl) v)
    let π := pullback.fst JL (pullback.fst (bcE D e φl) v)
    let hs' := pullback.snd vJ π
    (∀ z : Hfin ℓ (pullback JL (pullback.fst (bcE D e φl) v)) ν 0,
      ∃ c : Hfin ℓ _ ν 0,
      pullbackFin ℓ hs' ν 0 z = pullbackFin ℓ (hs' ≫ Js ≫ as ≫ pullback.snd pL TL) ν 0 c) →
      let m := (Scheme.pointSmallEtale TL).sheafFiber.map
        ((bcHigher D e φl 2).map (shriekGenMap ℓ JL vJ ν))
      Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1) := by sorry
