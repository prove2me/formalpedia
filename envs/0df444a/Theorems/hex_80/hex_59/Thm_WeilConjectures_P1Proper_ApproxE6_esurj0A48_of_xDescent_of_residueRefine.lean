-- Prove2me | Theorems.hex_80.hex_59.Thm_WeilConjectures_P1Proper_ApproxE6_esurj0A48_of_xDescent_of_residueRefine
-- name    : WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_xDescent_of_residueRefine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:06.168954+00:00
-- url     : https://prove2.me/theorems/80590c1f-6875-5184-ae8e-000887823c76
-- title:
--   Descent with residue refinement gives the extension property
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. Let $\mathcal C$ be a class of local rings satisfying `ESurj0A48` and noetherian. Assume every proper $X$ over $A$ is the base change of a proper $X'$ over some $A'\in\mathcal C$ along a local map $\varphi:A'\to A$, such that for every finitely generated $\kappa(A')$-algebra $C$ with $\tau:C\to\kappa(A)$ over $\kappa(\varphi)$ there is a factorization $A'\to A_2\to A$ by local maps with $A_2\in\mathcal C$ and $\tau$ factoring through $\kappa(A_2)$. Then `ESurj0A48 A`.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemmas 8.3, 8.10 and 10.1 (tags 01ZO, 07RP, 01ZM), p. 19–25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers

open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_xDescent_of_residueRefine {A : Type u} [CommRing A] [IsLocalRing A]
    (𝒞 : ∀ (A' : Type u) [CommRing A'] [IsLocalRing A'], Prop)
    (h𝒞 : ∀ (A' : Type u) [CommRing A'] [IsLocalRing A'], 𝒞 A' →
      ESurj0A48 A' ∧ IsNoetherianRing A')
    (hX : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsProper f →
      ∃ (A' : Type u) (_ : CommRing A') (_ : IsLocalRing A') (_ : 𝒞 A') (φ : A' →+* A)
        (_ : IsLocalHom φ),
        (∀ (C : Type u) [CommRing C] [Algebra (ResidueField A') C]
          [Algebra.FiniteType (ResidueField A') C] (τ : C →+* ResidueField A),
          τ.comp (algebraMap (ResidueField A') C) = ResidueField.map φ →
          ∃ (A₂ : Type u) (_ : CommRing A₂) (_ : IsLocalRing A₂) (_ : 𝒞 A₂) (ψ : A' →+* A₂)
            (_ : IsLocalHom ψ) (φ₂ : A₂ →+* A) (_ : IsLocalHom φ₂), φ₂.comp ψ = φ ∧
            ∃ σ : C →+* ResidueField A₂, σ.comp (algebraMap (ResidueField A') C) =
              ResidueField.map ψ ∧ (ResidueField.map φ₂).comp σ = τ) ∧
        ∃ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of A')) (_ : IsProper f')
          (a : X ⟶ X'), IsPullback a f f' (Spec.map (CommRingCat.ofHom φ))) :
    ESurj0A48 A := by sorry
