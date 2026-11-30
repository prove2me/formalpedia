-- Prove2me | Theorems.hex_49.hex_7c.Thm_FiniteEnergyPlane_isCompl_prod_map_tangent
-- name    : FiniteEnergyPlane.isCompl_prod_map_tangent
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T10:55:14.602203+00:00
-- url     : https://prove2.me/theorems/497c05a7-f7f1-54dc-b206-01a69fe4ef7e
-- title:
--   L × L is complementary to its image under a block lower-triangular operator when E = L ⊕ AL
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $L\subseteq E$ a linear subspace, and $A,K\in\mathcal L(E)$ with $A$ injective and
--   $$E=L\oplus AL .$$
--   Let $T\in\mathcal L(E\times E)$ be the block lower-triangular operator $T(a,b)=(Aa,\ Ab+Ka)$. Then
--   $$E\times E=(L\times L)\oplus T(L\times L).$$
--
--   Role: the subspace $L\times L$ is totally real for the tangent almost complex structure $J^T(x,\xi)(a,b)=(J(x)a,\ J(x)b+DJ(x)\xi\,a)$ on $TE=E\times E$ whenever $L$ is totally real for $J(x)$.
--
--   **Formalization Note** $E=L\oplus BL$ is `IsCompl L (L.map (B : E →ₗ[ℝ] E))`; $L\times L$ is `L.prod L`, and $T$ is `(A.comp fst).prod (A.comp snd + K.comp fst)`.
-- source:
--   Standard linear algebra

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FiniteEnergyPlane

/-- If `E = L ⊕ A L` with `A` injective, then `E × E = (L × L) ⊕ T(L × L)` for the block lower-triangular
operator `T(a, b) = (A a, A b + K a)`. -/
theorem isCompl_prod_map_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A K : E →L[ℝ] E) (hA : Function.Injective A)
    (L : Submodule ℝ E) (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    IsCompl (L.prod L) ((L.prod L).map
      ((((A.comp (ContinuousLinearMap.fst ℝ E E)).prod
        (A.comp (ContinuousLinearMap.snd ℝ E E) + K.comp (ContinuousLinearMap.fst ℝ E E))) :
          E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) := by
  sorry

end FiniteEnergyPlane
