-- Prove2me | Theorems.hex_d3.hex_e8.Thm_WeilConjectures_Etale_exists_etale_point_split
-- name    : WeilConjectures.Etale.exists_etale_point_split
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:53.869727+00:00
-- url     : https://prove2.me/theorems/d3e82c4c-64d7-5e98-b56d-50175fc4513c
-- title:
--   Splitting a finite algebra étale locally along geometric points
-- statement:
--   Let $A\to B$ be finite, $\Omega$ algebraically closed and $\beta_i:B\to\Omega$ ($i\in\iota$) all the $A$-points of $B$, and for each $i$ an étale $B$-algebra $C_i$ with a point over $\beta_i$. There is an étale $A$-algebra $A'$ with a point over $A\to\Omega$ such that $A'\otimes_AB$ splits as a product with factors mapping to the $C_i$.
-- source:
--   Auxiliary lemma of this formalization (étale local structure, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_19.Def_WeilConjectures_Etale_FiniteGeometricPoints

open WeilConjectures
open WeilConjectures.Etale
open TensorProduct
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  {Ω : Type v} [Field Ω] [Algebra A Ω]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.exists_etale_point_split {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
    {ι : Type u} (β : ι → B →ₐ[A] Ω) (hβ : Function.Bijective β)
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra B (C i)]
    [∀ i, Algebra A (C i)] [∀ i, IsScalarTower A B (C i)] [∀ i, Algebra.Etale B (C i)]
    (γ : ∀ i, C i →ₐ[A] Ω) (hγ : ∀ i b, γ i (algebraMap B (C i) b) = β i b) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω) (e : ι → A' ⊗[A] B)
      (σ : ∀ i, C i →+* Localization.Away (e i)),
      (∀ i, (σ i).comp (algebraMap B (C i)) = (algebraMap (A' ⊗[A] B) _).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      Ideal.span (Set.range e) = ⊤ ∧
      (∀ i (μ : B →ₐ[A] Ω), evPt φ μ (e i) ≠ 0 → μ = β i) ∧
      (∀ i, ∃ ε : Localization.Away (e i) →+* Ω,
        ε.comp (algebraMap _ _) = (evPt φ (β i)).toRingHom ∧ ε.comp (σ i) = (γ i).toRingHom) := by sorry
