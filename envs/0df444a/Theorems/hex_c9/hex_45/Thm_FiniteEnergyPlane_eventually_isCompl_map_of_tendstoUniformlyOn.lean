-- Prove2me | Theorems.hex_c9.hex_45.Thm_FiniteEnergyPlane_eventually_isCompl_map_of_tendstoUniformlyOn
-- name    : FiniteEnergyPlane.eventually_isCompl_map_of_tendstoUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T10:29:25.837076+00:00
-- url     : https://prove2.me/theorems/c9456a63-e48f-5286-970c-7e44bfac20b7
-- title:
--   The complement condition E = L ⊕ A(x)L persists under uniform convergence on a compact set
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $L\subseteq E$ a linear subspace, $X$ a topological space and $K\subseteq X$ compact. Let $A:X\to\mathcal L(E)$ be continuous on $K$ such that for every $x\in K$ the operator $A(x)$ is injective and
--   $$E=L\oplus A(x)L .$$
--   If $A_\nu\to A$ uniformly on $K$, then there is $N$ such that $E=L\oplus A_\nu(x)L$ for every $\nu\ge N$ and every $x\in K$.
--
--   Role: transfers total reality of a subspace from a limit family of almost complex structures to the members of a converging sequence, uniformly over a compact set.
--
--   **Formalization Note** $E=L\oplus B L$ is `IsCompl L (L.map (B : E →ₗ[ℝ] E))`; the conclusion is `∀ᶠ ν in atTop, ∀ x ∈ K, …`.
-- source:
--   Standard linear algebra and topology

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `L` be a linear subspace of a finite-dimensional real normed space `E`, `K` a compact subset of a
topological space `X`, and `A : X → (E →L[ℝ] E)` continuous on `K` such that, for every `x ∈ K`, the map
`A x` is injective and `E = L ⊕ A(x) L`. If `Aν → A` uniformly on `K`, then for all large `ν` one has
`E = L ⊕ Aν(x) L` for every `x ∈ K`. -/
theorem eventually_isCompl_map_of_tendstoUniformlyOn {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E)
    (K : Set X) (hK : IsCompact K) (A : X → E →L[ℝ] E) (Aν : ℕ → X → E →L[ℝ] E)
    (hA : ContinuousOn A K) (hinj : ∀ x ∈ K, Function.Injective (A x))
    (hcompl : ∀ x ∈ K, IsCompl L (L.map (A x : E →ₗ[ℝ] E)))
    (hconv : TendstoUniformlyOn Aν A atTop K) :
    ∀ᶠ ν in atTop, ∀ x ∈ K, IsCompl L (L.map (Aν ν x : E →ₗ[ℝ] E)) := by
  sorry

end FiniteEnergyPlane
