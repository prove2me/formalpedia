-- Prove2me | Theorems.hex_6c.hex_d6.Thm_WeilConjectures_Etale_restrict_stage
-- name    : WeilConjectures.Etale.restrict_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:30.302466+00:00
-- url     : https://prove2.me/theorems/6cd6cd9d-a043-5cb0-a0c8-e73baf06ba9d
-- title:
--   Passing the relative step to a finer étale stage
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$).
--
--   Let $\varphi_1:B\to B_1$, $\chi:B_1\to B_2$ with $\operatorname{Spec}\chi$ étale and $\varphi_2=\chi\circ\varphi_1$, $U$ affine with an étale $j_1:U\to W_{0,B_1}$, $u\in U$ over $w_0$, and $y\in\operatorname{Spec}B_2$ over the image of $u$. Then there are an affine $U'$ with an étale $j_2:U'\to W_{0,B_2}$ and $u'\in U'$ over $w_0$ and $y$ such that: if $\chi^*R^qf_{B_1!}(\Lambda_{J_1\circ j_1}\to\Lambda_{J_1})=0$ then $R^qf_{B_2!}(\Lambda_{J_2\circ j_2}\to\Lambda_{J_2})=0$; and a factorization through $\Lambda$ after $\chi^*$ in degree $2$ gives a factorization through $\Lambda$ over $B_2$ (no monomorphism condition is involved).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.restrict_stage (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] (w₀ : W₀) {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    (φ₁ : B →+* B₁) (χ : B₁ →+* B₂) (φ₂ : B →+* B₂) (hφ : φ₂ = χ.comp φ₁)
    [AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom χ))]
    {U : Scheme.{0}} (j₁ : U ⟶ bcW₀ D e j₀ φ₁) [AlgebraicGeometry.Etale j₁] [IsAffine U] (u : U)
    (hu : pullback.fst j₀ _ (j₁ u) = w₀) (y : Spec (.of B₂))
    (hy : Spec.map (CommRingCat.ofHom χ) y = bcPi D e j₀ φ₁ (j₁ u)) (ν : ℕ) :
    ∃ (U' : Scheme.{0}) (j₂ : U' ⟶ bcW₀ D e j₀ φ₂) (_ : AlgebraicGeometry.Etale j₂) (u' : U'),
      IsAffine U' ∧ pullback.fst j₀ _ (j₂ u') = w₀ ∧ bcPi D e j₀ φ₂ (j₂ u') = y ∧
      (∀ q, (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).map
          ((bcHigher D e φ₁ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₁) j₁ ν)) = 0 →
        (bcHigher D e φ₂ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₂) j₂ ν) = 0) ∧
      ((∃ (α : (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
            ((bcHigher D e φ₁ 2).obj (shriekGen ℓ (j₁ ≫ bcJ₀ D e j₀ φ₁) ν)) ⟶
            (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
              (shriekGen ℓ (𝟙 (Spec (.of B₁))) ν))
          (β : (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
              (shriekGen ℓ (𝟙 (Spec (.of B₁))) ν) ⟶
            (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
              ((bcHigher D e φ₁ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ₁) ν))),
          α ≫ β = (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).map
            ((bcHigher D e φ₁ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₁) j₁ ν))) →
        ∃ (α : (bcHigher D e φ₂ 2).obj (shriekGen ℓ (j₂ ≫ bcJ₀ D e j₀ φ₂) ν) ⟶
            shriekGen ℓ (𝟙 (Spec (.of B₂))) ν)
          (β : shriekGen ℓ (𝟙 (Spec (.of B₂))) ν ⟶
            (bcHigher D e φ₂ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ₂) ν)),
          α ≫ β = (bcHigher D e φ₂ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₂) j₂ ν)) := by sorry
