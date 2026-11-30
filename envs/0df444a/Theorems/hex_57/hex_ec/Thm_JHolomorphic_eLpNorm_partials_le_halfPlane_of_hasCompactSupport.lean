-- Prove2me | Theorems.hex_57.hex_ec.Thm_JHolomorphic_eLpNorm_partials_le_halfPlane_of_hasCompactSupport
-- name    : JHolomorphic.eLpNorm_partials_le_halfPlane_of_hasCompactSupport
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:25:38.106303+00:00
-- url     : https://prove2.me/theorems/57ec485d-cdc5-50c8-aea3-e83b234f246e
-- title:
--   L^p estimate for the constant-coefficient Cauchy–Riemann operator on the half-plane with totally real boundary values
-- statement:
--   Let $1<p<\infty$, let $E$ be a finite-dimensional real vector space, $J_0$ a linear complex structure on $E$ ($J_0^2=-1$), and $L\subseteq E$ a linear subspace with $E=L\oplus J_0L$. Let $\mathbb H=\{\operatorname{Im}z>0\}$. There is a constant $C$ with the following property. Let $\xi:\mathbb C\to E$ have compact support, be continuous on $\overline{\mathbb H}=\{\operatorname{Im}z\ge0\}$ and of class $C^1$ on $\mathbb H$, with $\xi(x)\in L$ for every real $x$, and with partial derivatives $\xi_s=D\xi(\cdot)1$ and $\xi_t=D\xi(\cdot)i$ in $L^p(\mathbb H)$. Then
--   $$\|\xi_s\|_{L^p(\mathbb H)}+\|\xi_t\|_{L^p(\mathbb H)}\le C\,\|\xi_s+J_0\xi_t\|_{L^p(\mathbb H)}.$$
--
--   Role: the half-plane, totally real boundary counterpart of the whole-plane estimate `JHolomorphic.eLpNorm_weakPartials_le_of_hasCompactSupport`; it is the constant-coefficient model for $L^p$ estimates of pseudoholomorphic half-disks with totally real boundary.
--
--   **Formalization Note** $J_0^2=-1$ is `J₀.comp J₀ = -ContinuousLinearMap.id ℝ E` and $E=L\oplus J_0L$ is `IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))`. The partials are the classical ones, `fderiv ℝ ξ z 1` and `fderiv ℝ ξ z Complex.I`; norms are `eLpNorm … (ENNReal.ofReal p)` for Lebesgue measure restricted to `{z | 0 < z.im}`, and `C` enters as `ENNReal.ofReal C`. Nothing is assumed about $\xi$ below the real axis beyond compact support.
-- source:
--   D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Let `1 < p < ∞`, let `J₀` be a complex structure on the finite-dimensional real space `E`
(`J₀ ∘ J₀ = -1`), and let `L ⊆ E` be a linear subspace with `E = L ⊕ J₀ L`. Write
`H = {Im z > 0}` for the open upper half-plane. There is a constant `C` such that for every
`ξ : ℂ → E` with compact support, continuous on the closed half-plane `{Im z ≥ 0}`, of class `C¹`
on `H`, with `ξ(x) ∈ L` for real `x` and with partial derivatives `ξₛ = Dξ(·) 1`,
`ξₜ = Dξ(·) i` in `L^p(H)`,
`‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ C ‖ξₛ + J₀ ξₜ‖_{L^p(H)}`. -/
theorem eLpNorm_partials_le_halfPlane_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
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

end JHolomorphic
