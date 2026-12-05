-- Prove2me | Theorems.hex_da.hex_34.Thm_WeilConjectures_Etale_trace_surjective_closedPoint_of_stages
-- name    : WeilConjectures.Etale.trace_surjective_closedPoint_of_stages
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:59.818156+00:00
-- url     : https://prove2.me/theorems/da343940-293b-55a8-80c3-6d4845efabf2
-- title:
--   Surjectivity at the closed point from surjectivity at the stages
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$. $\Lambda_J\cong J_!\Lambda$ denotes the canonical identification of the generator with the extension by zero of the constant sheaf, and $\mathrm{aug}_J:J_!\Lambda\to\Lambda$ the augmentation (counit).
--
--   Let $j_0:W_0\to W$ be étale with $W_0$ affine and $w_0\in W_0$ over $s$. Let $T_B:R^2f_!\Lambda_W\to\Lambda_{\operatorname{Spec}B}$ and, for each $l\in I_0$, $T_l:R^2f_{B_l!}\Lambda_{W_{B_l}}\to\Lambda_{\operatorname{Spec}B_l}$ be compatible with base change ($\varphi_l^*T_B=T_l\circ$ base change map). Assume that for each $l$, each affine $V$ with an étale $g:V\to W_{0,B_l}$ and $y\in V$ over $w_0$, and each geometric point $c$ of $\operatorname{Spec}\mathcal O^{sh}$ over the closed point whose image in $\operatorname{Spec}B_l$ is the image of $y$, the map $T_l\circ R^2f_{B_l!}(\mathrm{aug}_{J_l}\circ(\Lambda_{J_l\circ g}\to\Lambda_{J_l}))$ is surjective on stalks at $c$. Then the conclusion of the trace surjectivity holds over $\mathcal O^{sh}$: there is $\tau$ with $\tau\circ R^2f'_!(\Lambda_{J\circ j}\to\Lambda_J)$ surjective on stalks at every geometric point over the closed point, for every affine étale $j$ with a point over $w_0$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 8.10 (tag 07RP), p. 21. Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 4.11 (tag 01Z4), p. 6. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.Etale.TorsionColim (zmodAb)

theorem WeilConjectures.Etale.trace_surjective_closedPoint_of_stages (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}}
    (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀) {Ω₀ : Type} [Field Ω₀]
    [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ)
    (T_B : (RfShriek.higher e D.f 2).obj (const W (zmodAb (ℓ ^ (ν + 1)))) ⟶ const (Spec (.of B)) (zmodAb (ℓ ^ (ν + 1))))
    (T : ∀ l : I₀ s, (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).obj (const (bcW D e (RSL.phi s l)) (zmodAb (ℓ ^ (ν + 1)))) ⟶
      const (Spec (.of ((RSL.Rf s).obj (op l)))) (zmodAb (ℓ ^ (ν + 1))))
    (hT : ∀ l : I₀ s,
      (smallEtalePullback (Spec.map (CommRingCat.ofHom (RSL.phi s l)))).map T_B ≫ (constIso (Spec.map (CommRingCat.ofHom (RSL.phi s l))) (zmodAb (ℓ ^ (ν + 1)))).hom =
        (higherShriekBaseChange e D.f (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))
            (IsPullback.of_hasPullback e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))) (IsPullback.of_hasPullback D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).app
            (const W (zmodAb (ℓ ^ (ν + 1)))) ≫
          (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map
            (constIso (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))) (zmodAb (ℓ ^ (ν + 1)))).hom ≫ T l)
    (H : ∀ (l : I₀ s) {V : Scheme.{0}} [IsAffine V] (g : V ⟶ bcW₀ D e j₀ (RSL.phi s l))
      [AlgebraicGeometry.Etale g] (y : V), pullback.fst j₀ _ (g y) = w₀ →
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω),
        (∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s)) →
        (g ≫ bcPi D e j₀ (RSL.phi s l)) y =
          (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom))) default →
        Function.Surjective ((Scheme.pointSmallEtale
            (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom)))).sheafFiber.map
          ((RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s l)) g ν) ≫
            (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map ((shriekGenIso ℓ (bcJ₀ D e j₀ (RSL.phi s l)) ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso (bcJ₀ D e j₀ (RSL.phi s l))).inv ≫
                (genShriekIso (bcJ₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1)) (termObj (bcW₀ D e j₀ (RSL.phi s l)))).hom ≫
                (shriek (bcJ₀ D e j₀ (RSL.phi s l))).map (genTermIso (bcW₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1))).hom ≫ etaleAug (bcJ₀ D e j₀ (RSL.phi s l)) (zmodAb (ℓ ^ (ν + 1)))) ≫ T l))) :
    ∃ τ : (bcHigher D e (algebraMap B (OSh s)) 2).obj
        (shriekGen ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) ν) ⟶
        const (Spec (OSh s)) (Lam.{0} ℓ ν),
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω)
        (_ : ∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s))
        {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [AlgebraicGeometry.Etale j]
        [IsAffine U] (y : U), pullback.fst j₀ _ (j y) = w₀ →
        Function.Surjective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).sheafFiber.map
          ((bcHigher D e (algebraMap B (OSh s)) 2).map
            (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j ν) ≫ τ)) := by sorry
