-- Prove2me | Theorems.hex_53.hex_6f.Thm_AlgebraicGeometry_Scheme_boundary_generic_points_finite_and_codim_one_valuation
-- name    : AlgebraicGeometry.Scheme.boundary_generic_points_finite_and_codim_one_valuation
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:17.409701+00:00
-- url     : https://prove2.me/theorems/536f57a4-a90c-59c2-9db3-55b34cdecd40
-- title:
--   Boundary components of an open in a normal noetherian integral scheme
-- statement:
--   Let $X$ be a noetherian integral scheme whose local rings are integrally closed, and $U\subseteq X$ open. Then the complement $X\setminus U$ has finitely many generic points, and for each generic point $z$ of $X\setminus U$ with $\dim\mathcal O_{X,z}=1$, the local ring $\mathcal O_{X,z}$ is a discrete valuation ring and there is a rank-one discrete valuation $v$ on the function field of $X$ whose valuation ring is $\mathcal O_{X,z}$ (i.e. $v(f)\le 1$ exactly for $f$ in the image of $\mathcal O_{X,z}$).
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 04L4) and its proof, p. 51–52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry.Scheme
set_option autoImplicit false
universe u
open AlgebraicGeometry TopologicalSpace Order
open scoped WithZero

theorem AlgebraicGeometry.Scheme.boundary_generic_points_finite_and_codim_one_valuation
    (X : Scheme.{u}) [hNoethX : IsNoetherian X] [hIntegralX : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) :
    (genericPoints ↥((U : Set X)ᶜ)).Finite ∧
    ∀ z : ↥((U : Set X)ᶜ), z ∈ genericPoints ↥((U : Set X)ᶜ) →
      ringKrullDim (X.presheaf.stalk z.1) = 1 →
      ∃ hDVR : IsDiscreteValuationRing (X.presheaf.stalk z.1),
        letI valuationRing : IsDiscreteValuationRing (X.presheaf.stalk z.1) := hDVR
        ∃ v : Valuation X.functionField ℤᵐ⁰,
          Valuation.IsRankOneDiscrete v ∧
          ∀ f : X.functionField, v f ≤ 1 ↔
            ∃ a : X.presheaf.stalk z.1,
              algebraMap (X.presheaf.stalk z.1) X.functionField a = f := by sorry
