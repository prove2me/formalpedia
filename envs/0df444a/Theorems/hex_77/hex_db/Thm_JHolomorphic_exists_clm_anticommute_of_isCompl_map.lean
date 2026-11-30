-- Prove2me | Theorems.hex_77.hex_db.Thm_JHolomorphic_exists_clm_anticommute_of_isCompl_map
-- name    : JHolomorphic.exists_clm_anticommute_of_isCompl_map
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:57:15.617728+00:00
-- url     : https://prove2.me/theorems/77dbea90-2a01-520c-8e60-d3c6a101a6c7
-- title:
--   A linear map fixing a totally real subspace and anticommuting with the complex structure
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $J_0:E\to E$ a linear complex structure ($J_0^2=-1$), and $L\subseteq E$ a linear subspace with $E=L\oplus J_0L$. Then there is a continuous linear map $R:E\to E$ with $Rv=v$ for every $v\in L$ and $RJ_0=-J_0R$.
--
--   Role: the linear-algebra input for transporting a function with values in $L$ on the real axis across the axis while keeping the operator $\partial_s+J_0\partial_t$ intact; reusable wherever totally real boundary conditions for a constant complex structure are handled by symmetry.
--
--   **Formalization Note** $J_0^2=-1$ is `J₀.comp J₀ = -ContinuousLinearMap.id ℝ E`, and $E=L\oplus J_0L$ is `IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))`. The anticommutation is the identity `R.comp J₀ = -(J₀.comp R)` of continuous linear maps.
-- source:
--   D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4 (linear algebra of totally real subspaces)

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

namespace JHolomorphic

/-- Let `J₀` be a complex structure on the finite-dimensional real space `E` (`J₀ ∘ J₀ = -1`) and
let `L ⊆ E` be a linear subspace with `E = L ⊕ J₀ L`. There is a continuous linear map
`R : E → E` that fixes `L` pointwise and anticommutes with `J₀`: `R v = v` for `v ∈ L` and
`R ∘ J₀ = -(J₀ ∘ R)`. -/
theorem exists_clm_anticommute_of_isCompl_map {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ R : E →L[ℝ] E, (∀ v ∈ L, R v = v) ∧ R.comp J₀ = -(J₀.comp R) := by
  sorry

end JHolomorphic
