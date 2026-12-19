-- Prove2me | Theorems.hex_61.hex_90.Thm_DbarRegularity_fderiv_inverse_comp_apply
-- name    : DbarRegularity.fderiv_inverse_comp_apply
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:39:12.561221+00:00
-- url     : https://prove2.me/theorems/6190c512-9139-53ad-85e2-f569cbbd4b00
-- title:
--   Derivative of the pointwise inverse of a family of linear maps
-- statement:
--   Let $E,F,G$ be real normed spaces with $F$ complete, and let $D:E\to L(F,G)$ be differentiable at $x$ with derivative $dD$, where $D(x)=e$ is an isomorphism $F\to G$ of normed spaces. Then $q\mapsto D(q)^{-1}$ is differentiable at $x$, and for every $h\in E$
--   $$\frac{d}{dq}\Big|_{q=x}D(q)^{-1}\,h=-\,e^{-1}\circ dD(h)\circ e^{-1}.$$
--
--   Role: the derivative of the inverse of a parametrized family of linear isomorphisms, e.g. of the differential of a chart along a curve. Used for the estimates on the zero section of graph charts in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $D(q)^{-1}$ is `(D q).inverse` (`ContinuousLinearMap.inverse`, defined as $0$ on non-invertible maps; near $x$ the maps are invertible), the derivative is `fderiv ℝ (fun q => (D q).inverse) x`, and $e$ is `e : F ≃L[ℝ] G` with `D x = e`; $e^{-1}$ is `(e.symm : G →L[ℝ] F)`. Differentiability with derivative $dD$ is `HasFDerivAt D dD x`.
-- source:
--   Standard (differential calculus)

import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace DbarRegularity

/-- Derivative of the pointwise inverse of a differentiable family of continuous linear maps. Let
`D : E → F →L[ℝ] G` have derivative `dD` at `x`, with `D x = e` a continuous linear equivalence and `F`
complete. Then `q ↦ (D q).inverse` is differentiable at `x`, and its derivative in the direction `h` is
`-(e⁻¹ ∘ dD h ∘ e⁻¹)`. -/
theorem fderiv_inverse_comp_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (D : E → F →L[ℝ] G) (x : E) (dD : E →L[ℝ] (F →L[ℝ] G))
    (hD : HasFDerivAt D dD x) (e : F ≃L[ℝ] G) (he : D x = e) :
    DifferentiableAt ℝ (fun q => (D q).inverse) x ∧
      ∀ h : E, fderiv ℝ (fun q => (D q).inverse) x h =
        -((e.symm : G →L[ℝ] F).comp ((dD h).comp (e.symm : G →L[ℝ] F))) := by
  sorry

end DbarRegularity
