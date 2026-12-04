-- Prove2me | Theorems.hex_86.hex_ec.Thm_FiniteEnergyPlane_exists_eLpNorm_partials_le_halfPlane_of_isCompact
-- name    : FiniteEnergyPlane.exists_eLpNorm_partials_le_halfPlane_of_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:37:59.844621+00:00
-- url     : https://prove2.me/theorems/86ec3622-87b7-5142-a198-fa1e95e6e21e
-- title:
--   Uniform half-plane L^p estimate for d_s + J_0 d_t over a compact family, totally real boundary
-- statement:
--   Let $1<p$, let $E$ be a finite-dimensional real vector space, $L\subseteq E$ a linear subspace, and $S$ a compact set of linear maps $J_0:E\to E$ with $J_0^2=-1$ and $E=L\oplus J_0L$ for every $J_0\in S$. Write $H=\{z\in\mathbb C:\operatorname{Im}z>0\}$. Then there is one constant $C$ such that for every $J_0\in S$ and every compactly supported $\xi:\mathbb C\to E$ which is continuous on $\{\operatorname{Im}z\ge0\}$, of class $C^1$ on $H$, satisfies $\xi(x)\in L$ for real $x$, and has partial derivatives $\xi_s,\xi_t\in L^p(H)$,
--   $$\|\xi_s\|_{L^p(H)}+\|\xi_t\|_{L^p(H)}\le C\,\|\xi_s+J_0\xi_t\|_{L^p(H)}.$$
--
--   Role: the constant of the half-plane estimate with totally real boundary condition can be chosen uniformly over a compact family of frozen structures, as needed for uniform boundary estimates of sequences of pseudoholomorphic half-disks. It is the boundary counterpart of `JHolomorphic.exists_eLpNorm_fderiv_le_of_isCompact`.
--
--   **Formalization Note** $H$ is `{z : ℂ | 0 < z.im}`; $\xi_s$ is `fderiv ℝ ξ z 1` and $\xi_t$ is `fderiv ℝ ξ z Complex.I`; $L^p(H)$ norms are `eLpNorm … (ENNReal.ofReal p) (volume.restrict H)`. The conditions on $S$ are `J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧ IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))` for `J₀ ∈ S`.
-- source:
--   Standard; cf. D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Uniform half-plane `L^p` estimate for `∂ₛ + J₀ ∂ₜ` over a compact family of structures. Let
`L` be a subspace of a finite-dimensional real vector space `E` and `S` a compact set of complex
structures `J₀` on `E` with `E = L ⊕ J₀ L`. Then one constant `C` gives, for every `J₀ ∈ S` and
every compactly supported `ξ`, continuous on `{Im z ≥ 0}`, `C¹` on `H = {Im z > 0}`, with `ξ(x) ∈ L`
on the real axis and partial derivatives in `L^p(H)`, `1 < p`,
`‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ C ‖ξₛ + J₀ ξₜ‖_{L^p(H)}`. -/
theorem exists_eLpNorm_partials_le_halfPlane_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (L : Submodule ℝ E)
    (S : Set (E →L[ℝ] E)) (hS : IsCompact S)
    (hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧
      IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ J₀ ∈ S, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end FiniteEnergyPlane
