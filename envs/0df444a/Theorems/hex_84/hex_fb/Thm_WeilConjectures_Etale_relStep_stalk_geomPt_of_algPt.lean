-- Prove2me | Theorems.hex_84.hex_fb.Thm_WeilConjectures_Etale_relStep_stalk_geomPt_of_algPt
-- name    : WeilConjectures.Etale.relStep_stalk_geomPt_of_algPt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:08.858509+00:00
-- url     : https://prove2.me/theorems/84fb538f-782a-59fb-a07f-fa34b41a5ffe
-- title:
--   From vanishing at a finite stage to vanishing over the strict henselization
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $l$ be a stage of the cofinal system of étale neighbourhoods of $s$ with ring $B_l$ ($\varphi_l:B\to B_l$, $\psi_l:B_l\to\mathcal O^{sh}$), and suppose the base changes of $X$, $W$, $W_0$ to $\mathcal O^{sh}$ and to $B_l$ fit into cartesian squares. Let $g:V\to W_{0,B_l}$ be étale and $U_2=V\times_{W_{0,B_l}}W_{0,\mathcal O^{sh}}$. For $x\in\operatorname{Spec}\mathcal O^{sh}$: if the stalk at $\operatorname{Spec}\overline{\kappa(x)}\to\operatorname{Spec}\mathcal O^{sh}\to\operatorname{Spec}B_l$ of $R^qf_{B_l!}(\Lambda_{J_l\circ g}\to\Lambda_{J_l})$ is zero ($J_l:W_{0,B_l}\to W_{B_l}$), then the stalk at $\operatorname{Spec}\kappa(x)^{\mathrm{sep}}$ of $R^qf'_!(\Lambda_{J\circ j_2}\to\Lambda_J)$ is zero, where $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$ and $j_2:U_2\to W_{0,\mathcal O^{sh}}$ is the projection.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the key step for relative curves: first over a strictly henselian base (« To begin with … »), then the factorization over $\Lambda_S$ by the base change theorem, pp. 147–148 (PDF pp. 163–164). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

set_option autoImplicit false
open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.relStep_stalk_geomPt_of_algPt (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (q ν : ℕ) (x : Spec (OSh s)) {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ bcW₀ D e j₀ (algebraMap B (OSh s)))
    [AlgebraicGeometry.Etale j₂]
    (H : (Scheme.pointSmallEtale (algPt (Spec (.of (OSh s))) x)).sheafFiber.map
      ((RfShriek.higher (bcE D e (algebraMap B (OSh s)))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) q).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0) :
    (Scheme.pointSmallEtale (geomPt _ x)).sheafFiber.map
      ((bcHigher D e (algebraMap B (OSh s)) q).map
        (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0 := by sorry
