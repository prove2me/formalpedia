-- Prove2me | Theorems.hex_63.hex_cb.Thm_WeilConjectures_Etale_relStep_finite_image2_bound_refinement
-- name    : WeilConjectures.Etale.relStep_finite_image2_bound_refinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T02:57:26.533181+00:00
-- url     : https://prove2.me/theorems/63cb3bb2-b25e-5c01-b77a-19ca91854970
-- title:
--   The bound on degree-two stalk images is stable under étale refinement
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $P_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, $e_{B'}:W_{B'}\to P_{B'}$ and $J_{B'}:W_{0,B'}\to W_{B'}$ for the base-changed maps, and $R^qf'_!$ for $R^q$ of the projection $P_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $e_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega_0\to\operatorname{Spec}B$ ($\Omega_0$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$, the colimit of the rings $B_l$ of its affine étale neighbourhoods $l$, with maps $\varphi_l:B\to B_l$ and $\psi_l:B_l\to\mathcal O^{sh}$; for $x\in\operatorname{Spec}\mathcal O^{sh}$, $\bar x$ is the geometric point $\operatorname{Spec}\overline{\kappa(x)}\to\operatorname{Spec}\mathcal O^{sh}$.
--
--   Let $W$ be affine, $j_0:W_0\to W$ étale with $W_0$ affine, $l$ an affine étale neighbourhood of $s$, and let $i_P:P_{\mathcal O^{sh}}\to P_{B_l}$, $i_W:W_{\mathcal O^{sh}}\to W_{B_l}$, $i_{W_0}:W_{0,\mathcal O^{sh}}\to W_{0,B_l}$ be morphisms making the squares over $\operatorname{Spec}\psi_l$, over $i_P$ and over $i_W$ cartesian. Let $v:V\to W_{0,B_l}$ be étale and $v':V\times_{W_{0,B_l}}W_{0,\mathcal O^{sh}}\to W_{0,\mathcal O^{sh}}$ its base change. If the stalk at $\bar x$ of $R^2f'_{\mathcal O^{sh}!}(\Lambda_{J_{\mathcal O^{sh}}\circ v'}\to\Lambda_{J_{\mathcal O^{sh}}})$ has finite image with at most $\ell^{\nu+1}$ elements, then for every étale $k:Z\to V\times_{W_{0,B_l}}W_{0,\mathcal O^{sh}}$ the same holds for $R^2f'_{\mathcal O^{sh}!}(\Lambda_{J_{\mathcal O^{sh}}\circ v'\circ k}\to\Lambda_{J_{\mathcal O^{sh}}})$, whose image is contained in the former.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.Etale.relStep_finite_image2_bound_refinement
    (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (ν : ℕ) (x : Spec (OSh s))
    (l : I₀ s) (iP : bcP D (algebraMap B (OSh s)) ⟶ bcP D (RSL.phi s l))
    (iW : bcW D e (algebraMap B (OSh s)) ⟶ bcW D e (RSL.phi s l))
    (iW₀ : bcW₀ D e j₀ (algebraMap B (OSh s)) ⟶ bcW₀ D e j₀ (RSL.phi s l))
    (_hP : IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (Spec.map (RSL.psi s l)))
    (_hJ : IsPullback iW (bcE D e (algebraMap B (OSh s))) (bcE D e (RSL.phi s l)) iP)
    (_hI : IsPullback iW₀ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (bcJ₀ D e j₀ (RSL.phi s l)) iW)
    {V : Scheme.{0}} (vJ : V ⟶ bcW₀ D e j₀ (RSL.phi s l)) [Etale vJ]
    (Ht : (Finite (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀) ν)))) ∧
      Nat.card (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀) ν)))) ≤ ℓ ^ (ν + 1))) :
    ∀ {Z : Scheme.{0}} (k : Z ⟶ pullback vJ iW₀) [Etale k],
      Finite (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (k ≫ pullback.snd vJ iW₀) ν)))) ∧
      Nat.card (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (k ≫ pullback.snd vJ iW₀) ν)))) ≤ ℓ ^ (ν + 1) := by sorry
