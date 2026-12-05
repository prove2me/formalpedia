-- Prove2me | Theorems.hex_c4.hex_c4.Thm_WeilConjectures_Etale_exists_etale_point_split_aux
-- name    : WeilConjectures.Etale.exists_etale_point_split_aux
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:55.95518+00:00
-- url     : https://prove2.me/theorems/c4c4f578-8989-55c6-abab-e72926be92e9
-- title:
--   Splitting a finite algebra along geometric points: inductive step
-- statement:
--   Auxiliary form of `exists_etale_point_split` with a finite index set and an injective enumeration of the $A$-points of $B$.
-- source:
--   Auxiliary lemma of this formalization (étale local structure, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad
import Definitions.hex_a0.hex_19.Def_WeilConjectures_Etale_FiniteGeometricPoints

open WeilConjectures
open WeilConjectures.Etale
open TensorProduct
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  {Ω : Type v} [Field Ω] [Algebra A Ω]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.exists_etale_point_split_aux [IsAlgClosed Ω] {ι : Type u} [Finite ι]
    (β : ι → B →ₐ[A] Ω) (hβ : ∀ μ : B →ₐ[A] Ω, ∃ i, β i = μ) (hβinj : Function.Injective β)
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra B (C i)] [∀ i, Algebra A (C i)]
    [∀ i, IsScalarTower A B (C i)] [∀ i, Algebra.Etale B (C i)]
    (γ : ∀ i, C i →ₐ[A] Ω) (hγ : ∀ i b, γ i (algebraMap B (C i) b) = β i b)
    (hrad : ∀ i c, γ i c ∈ radField (algebraMap A Ω)) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω) (e : ι → A' ⊗[A] B) (σ : ∀ i, C i →+* Localization.Away (e i)),
      (∀ i, (σ i).comp (algebraMap B (C i)) = (algebraMap (A' ⊗[A] B) _).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      Ideal.span (Set.range e) = ⊤ ∧
      (∀ i (μ : B →ₐ[A] Ω), evPt φ μ (e i) ≠ 0 → μ = β i) ∧
      (∀ i, ∃ ε : Localization.Away (e i) →+* Ω,
        ε.comp (algebraMap _ _) = (evPt φ (β i)).toRingHom ∧ ε.comp (σ i) = (γ i).toRingHom) := by sorry
