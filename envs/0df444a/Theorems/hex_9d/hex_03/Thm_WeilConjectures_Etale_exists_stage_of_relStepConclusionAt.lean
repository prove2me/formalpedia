-- Prove2me | Theorems.hex_9d.hex_03.Thm_WeilConjectures_Etale_exists_stage_of_relStepConclusionAt
-- name    : WeilConjectures.Etale.exists_stage_of_relStepConclusionAt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:40:54.875939+00:00
-- url     : https://prove2.me/theorems/9d039eb3-85e0-5af3-9c4f-5bd886837f73
-- title:
--   The relative step descends from the colimit to a stage
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). The conclusion of the relative step over a ring $B'$ (`RelStepConclusionAt`) is: an affine $U_2$ with an étale $j_2:U_2\to W_{0,B'}$ and a point over $w_0$ such that, with $J:W_{0,B'}\to W_{B'}$, $R^qf'_!(\Lambda_{J\circ j_2}\to\Lambda_J)$ is zero for $q\neq 2$ and, for $q=2$, factors through the constant sheaf $\Lambda$ on $\operatorname{Spec}B'$ with a monomorphism as second factor.
--
--   Let $W$, $W_0$ be affine, $(R_i)$ a filtered system of $B$-algebras with colimit $O$, and assume that the base change maps of $R^qf_{R_i!}$ along $\operatorname{Spec}O\to\operatorname{Spec}R_i$ are isomorphisms for all models (hypothesis `Hiso`). If the relative step holds over $O$ at $w_0$, then there are a stage $i$, an affine $U$ with an étale $j:U\to W_{0,R_i}$ and $u\in U$ over $w_0$, whose image in $\operatorname{Spec}R_i$ comes from $\operatorname{Spec}O$, such that after pullback to $\operatorname{Spec}O$ the map $R^qf_{R_i!}(\Lambda_{J\circ j}\to\Lambda_J)$ vanishes for $q\neq 2$ and factors through $\Lambda$ with a monomorphism as second factor for $q=2$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ), cohomology of a limit of qcqs schemes with affine transition maps, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.exists_stage_of_relStepConclusionAt (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀) (ν : ℕ)
    {I : Type} [SmallCategory I] [IsCofiltered I] (R : Iᵒᵖ ⥤ CommRingCat.{0})
    (φ : ∀ i, B →+* R.obj (Opposite.op i))
    (hφ : ∀ {i j : I} (a : i ⟶ j), (R.map a.op).hom.comp (φ j) = φ i)
    {c : Cocone R} (hc : IsColimit c) (φO : B →+* c.pt)
    (hφO : ∀ i, (c.ι.app (Opposite.op i)).hom.comp (φ i) = φO)
    (Hiso : ∀ (i : I) (q : ℕ) {U' P' : Scheme.{0}} (j' : U' ⟶ P') (p' : P' ⟶ Spec (.of c.pt))
      [IsOpenImmersion j'] [QuasiCompact p'] [QuasiSeparated p'] {i' : P' ⟶ bcP D (φ i)}
      {u' : U' ⟶ bcW D e (φ i)}
      (hJ : IsPullback u' j' (bcE D e (φ i)) i')
      (hP : IsPullback i' p' (pullback.snd D.f (Spec.map (CommRingCat.ofHom (φ i))))
        (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))),
      IsIso (higherShriekBaseChange (bcE D e (φ i))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (φ i)))) j' p' hJ hP q))
    (hSL : RelStepConclusionAt ℓ D e j₀ φO ν w₀) :
    ∃ (i : I) (U : Scheme.{0}) (j : U ⟶ bcW₀ D e j₀ (φ i)) (_ : AlgebraicGeometry.Etale j) (u : U),
      IsAffine U ∧ pullback.fst j₀ _ (j u) = w₀ ∧
      (∃ y : Spec (.of c.pt), Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom) y =
        bcPi D e j₀ (φ i) (j u)) ∧
      (∀ q, q ≠ 2 →
        (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).map
          ((bcHigher D e (φ i) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (φ i)) j ν)) = 0) ∧
      ∃ (α : (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            ((bcHigher D e (φ i) 2).obj (shriekGen ℓ (j ≫ bcJ₀ D e j₀ (φ i)) ν)) ⟶
          (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            (shriekGen ℓ (𝟙 (Spec (.of (R.obj (Opposite.op i))))) ν))
        (β : (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            (shriekGen ℓ (𝟙 (Spec (.of (R.obj (Opposite.op i))))) ν) ⟶
          (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            ((bcHigher D e (φ i) 2).obj (shriekGen ℓ (bcJ₀ D e j₀ (φ i)) ν))),
        Mono β ∧ α ≫ β =
          (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).map
          ((bcHigher D e (φ i) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (φ i)) j ν)) := by sorry
