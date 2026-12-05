-- Prove2me | Theorems.hex_c5.hex_2d.Thm_WeilConjectures_Etale_relStep_stalk_strictHenselization_of_stage
-- name    : WeilConjectures.Etale.relStep_stalk_strictHenselization_of_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:40:56.141971+00:00
-- url     : https://prove2.me/theorems/c52da735-726d-5cbc-b5ac-a711330a1be4
-- title:
--   Vanishing at a stage gives vanishing of stalks over the strict henselization
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$.
--
--   Let $l\in I_0$, $q,\nu\in\mathbb N$, $x\in\operatorname{Spec}\mathcal O^{sh}$, cartesian squares relating $X_{\mathcal O^{sh}}$, $W_{\mathcal O^{sh}}$, $W_{0,\mathcal O^{sh}}$ to their counterparts over $B_l$, $g:V\to W_{0,B_l}$ étale and $j_2:U_2\to W_{0,\mathcal O^{sh}}$ its base change. If the stalk at $\operatorname{Spec}\overline{\kappa(x)}\to\operatorname{Spec}\mathcal O^{sh}\to\operatorname{Spec}B_l$ of $R^qf_{B_l!}(\Lambda_{J_l\circ g}\to\Lambda_{J_l})$ is zero, then the stalk at $\operatorname{Spec}\kappa(x)^{\mathrm{sep}}$ of $R^qf'_!(\Lambda_{J\circ j_2}\to\Lambda_J)$ is zero.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 29.8 (tag 04FN): a morphism of geometric points induces an isomorphism of stalks, p. 36–37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

set_option autoImplicit false
open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.Etale.ShStalk

theorem WeilConjectures.Etale.relStep_stalk_strictHenselization_of_stage (ℓ : ℕ) [Fact ℓ.Prime] {B : Type}
    [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}}
    (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (l : I₀ s) (q ν : ℕ) (x : Spec (OSh s))
    {iP : bcP D (algebraMap B (OSh s)) ⟶ bcP D (WeilConjectures.Etale.RSL.phi s l)}
    {iW : bcW D e (algebraMap B (OSh s)) ⟶ bcW D e (WeilConjectures.Etale.RSL.phi s l)}
    {iW₀ : bcW₀ D e j₀ (algebraMap B (OSh s)) ⟶ bcW₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)}
    (hP : IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s l))))
      (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.psi s l).hom)))
    (hJ : IsPullback iW (bcE D e (algebraMap B (OSh s))) (bcE D e (WeilConjectures.Etale.RSL.phi s l)) iP)
    (hAq : IsPullback iW₀ (bcJ₀ D e j₀ (algebraMap B (OSh s)))
      (bcJ₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)) iW)
    {V U₂ : Scheme.{0}} (g : V ⟶ bcW₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)) [AlgebraicGeometry.Etale g]
    (j₂ : U₂ ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [AlgebraicGeometry.Etale j₂] {x₂ : U₂ ⟶ V}
    (hH : IsPullback x₂ j₂ g iW₀)
    (H : (Scheme.pointSmallEtale (algPt (Spec (.of (OSh s))) x ≫
        Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.psi s l).hom))).sheafFiber.map
      ((RfShriek.higher (bcE D e (WeilConjectures.Etale.RSL.phi s l))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s l)))) q).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)) g ν)) = 0) :
    (Scheme.pointSmallEtale (geomPt _ x)).sheafFiber.map
      ((bcHigher D e (algebraMap B (OSh s)) q).map
        (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0 := by sorry
