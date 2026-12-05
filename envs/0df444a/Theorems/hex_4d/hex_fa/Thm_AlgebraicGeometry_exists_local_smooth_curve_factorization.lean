-- Prove2me | Theorems.hex_4d.hex_fa.Thm_AlgebraicGeometry_exists_local_smooth_curve_factorization
-- name    : AlgebraicGeometry.exists_local_smooth_curve_factorization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:27.899154+00:00
-- url     : https://prove2.me/theorems/4dfa2237-ed9e-5245-864c-bde42bfd34b2
-- title:
--   Locally, a smooth morphism of relative dimension $d+2$ factors as a smooth curve over $\mathbb A^{d+1}$
-- statement:
--   Let $f:X\to S$ be smooth of relative dimension $d+2$ and $x\in X$. There are an open $U\ni x$ and an étale $\pi:U\to\mathbb A^{d+2}_S$ over $S$ such that, with $\mathbb A^{d+2}_S\cong\mathbb A^1_{\mathbb A^{d+1}_S}$, the composite $U\to\mathbb A^{d+1}_S$ is smooth of relative dimension $1$ (and $\mathbb A^{d+1}_S\to S$ smooth of relative dimension $d+1$).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.37.21 (tag 054L), p. 83; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, proof of 2.14, p. 363. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_84.hex_7a.Def_AlgebraicGeometry_SmoothRelativeCurveFactorization

open AlgebraicGeometry
set_option autoImplicit false
universe u
open CategoryTheory
open scoped AlgebraicGeometry

theorem AlgebraicGeometry.exists_local_smooth_curve_factorization
    {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ)
    [instSmooth : SmoothOfRelativeDimension (d + 2) f] (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (π : U.toScheme ⟶ 𝔸(ULift.{u} (Fin (d + 2)); S)),
      Etale π ∧
      π ≫ (𝔸(ULift.{u} (Fin (d + 2)); S) ↘ S) = U.ι ≫ f ∧
      SmoothOfRelativeDimension 1 (π ≫ affineCurveProjection S d) ∧
      SmoothOfRelativeDimension (d + 1)
        (𝔸(ULift.{u} (Fin (d + 1)); S) ↘ S) ∧
      ∃ e : 𝔸(ULift.{u} (Fin (d + 2)); S) ≅
          𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)),
        e.hom ≫ (𝔸(ULift.{u} (Fin 1);
          𝔸(ULift.{u} (Fin (d + 1)); S)) ↘ 𝔸(ULift.{u} (Fin (d + 1)); S)) =
            affineCurveProjection S d ∧ Etale (π ≫ e.hom) := by sorry
