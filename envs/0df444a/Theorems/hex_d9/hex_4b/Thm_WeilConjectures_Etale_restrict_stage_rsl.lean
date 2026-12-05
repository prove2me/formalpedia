-- Prove2me | Theorems.hex_d9.hex_4b.Thm_WeilConjectures_Etale_restrict_stage_rsl
-- name    : WeilConjectures.Etale.restrict_stage_rsl
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:41:00.699804+00:00
-- url     : https://prove2.me/theorems/d94b4700-decf-52f0-85a1-1fd88b614e27
-- title:
--   Passing the relative step along a transition map of the neighbourhood system
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$.
--
--   Let $g:k\to i$ in $I_0$, $U$ affine with an étale $j:U\to W_{0,B_i}$, $u\in U$ over $w_0$ whose image in $\operatorname{Spec}B_i$ comes from $y\in\operatorname{Spec}\mathcal O^{sh}$. Then there are an affine $U'$ with an étale $j_2:U'\to W_{0,B_k}$ and $u'$ over $w_0$, with image coming from $\operatorname{Spec}\mathcal O^{sh}$, such that the vanishing (for each $q$) and the factorization through $\Lambda$ in degree $2$ of the generator map after pullback along $\operatorname{Spec}B_k\to\operatorname{Spec}B_i$ pass to the generator map of $j_2$ over $B_k$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.restrict_stage_rsl (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] (w₀ : W₀) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) {i k : I₀ s} (g : k ⟶ i) {U : Scheme.{0}}
    (j : U ⟶ bcW₀ D e j₀ (RSL.phi s i)) [AlgebraicGeometry.Etale j] [IsAffine U] (u : U)
    (hu : pullback.fst j₀ _ (j u) = w₀) (y : Spec (.of (OSh s)))
    (hy : Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op i)).hom) y =
      bcPi D e j₀ (RSL.phi s i) (j u)) (ν : ℕ) :
    ∃ (U' : Scheme.{0}) (j₂ : U' ⟶ bcW₀ D e j₀ (RSL.phi s k)) (_ : AlgebraicGeometry.Etale j₂)
      (u' : U'), IsAffine U' ∧ pullback.fst j₀ _ (j₂ u') = w₀ ∧
      (∃ y' : Spec (.of (OSh s)),
        Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op k)).hom) y' =
          bcPi D e j₀ (RSL.phi s k) (j₂ u')) ∧
      (∀ q, (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).map
          ((bcHigher D e (RSL.phi s i) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s i)) j ν)) = 0 →
        (bcHigher D e (RSL.phi s k) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s k)) j₂ ν) = 0) ∧
      ((∃ (α : (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
            ((bcHigher D e (RSL.phi s i) 2).obj (shriekGen ℓ (j ≫ bcJ₀ D e j₀ (RSL.phi s i)) ν)) ⟶
            (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
              (shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op i))))) ν))
          (β : (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
              (shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op i))))) ν) ⟶
            (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).obj
              ((bcHigher D e (RSL.phi s i) 2).obj (shriekGen ℓ (bcJ₀ D e j₀ (RSL.phi s i)) ν))),
          α ≫ β = (smallEtalePullback (((RSL.Rf s).rightOp ⋙ Scheme.Spec).map g)).map
            ((bcHigher D e (RSL.phi s i) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s i)) j ν))) →
        ∃ (α : (bcHigher D e (RSL.phi s k) 2).obj
              (shriekGen ℓ (j₂ ≫ bcJ₀ D e j₀ (RSL.phi s k)) ν) ⟶
            shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op k))))) ν)
          (β : shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op k))))) ν ⟶
            (bcHigher D e (RSL.phi s k) 2).obj (shriekGen ℓ (bcJ₀ D e j₀ (RSL.phi s k)) ν)),
          α ≫ β = (bcHigher D e (RSL.phi s k) 2).map
            (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s k)) j₂ ν)) := by sorry
