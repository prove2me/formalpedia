-- Prove2me | Theorems.hex_79.hex_34.Thm_FiniteEnergyPlane_piDs_shiftA_comp_affine
-- name    : FiniteEnergyPlane.piDs_shiftA_comp_affine
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T12:36:44.052513+00:00
-- url     : https://prove2.me/theorems/79349936-097b-4e5f-86d9-f80cd617385e
-- title:
--   The $\xi$-derivative of a translated and affinely rescaled map
-- statement:
--   Let $S = H^{-1}(1) \subset \mathbb{R}^4$ be a strictly star-shaped level and $u : \mathbb{C} \to \mathbb{R}^4$ a map. For $c, \delta \in \mathbb{R}$ and $a, w \in \mathbb{C}$, suppose $u$ avoids $0$ near $a + \delta w$ and $\mathrm{proj} \circ u$ is differentiable at $a + \delta w$. Let $c \cdot u = e^{2c} u$ be the translation of $u$ in the $\mathbb{R}$-direction of the symplectization. Then
--   $$\pi\,\partial_s\big[(c \cdot u)(a + \delta\, \cdot\,)\big](w) = \delta\; \pi\,\partial_s u(a + \delta w),$$
--   where $\pi\,\partial_s$ denotes the $\xi$-component of $\partial_s(\mathrm{proj} \circ \cdot)$ in the global frame of $\xi$.
--
--   Role: computes the $\xi$-derivative of rescaled maps in bubbling-off and soft-rescaling arguments, so that nonvanishing of $\pi\,du$ transfers to the rescalings.
--
--   Formalization note: $\pi\,\partial_s$ is `piDs` and $c \cdot u$ is `shiftA c u`.
-- source:
--   Elementary chain rule; used in U. Hryniewicz, P. A. S. Salomão, On the existence of disk-like global sections for Reeb flows on the tight 3-sphere, Duke Math. J. 160 (2011), § 5.3

import Definitions.hex_7f.hex_5e.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The `ξ`-component `π ∂ₛ` (`piDs`, global frame) of a translated and affinely reparametrized map:
if `u` avoids `0` near `a + δ w` and `proj ∘ u` is differentiable at `a + δ w`, then for every
`c ∈ ℝ` the map `w ↦ (c · u)(a + δ w)` satisfies `π ∂ₛ(c · u)(a + δ ·)(w) = δ · π ∂ₛu(a + δ w)`. -/
theorem piDs_shiftA_comp_affine (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (c δ : ℝ) (a w : ℂ) (hu0 : ∀ᶠ y in 𝓝 (a + (δ : ℂ) * w), u y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z => proj H (u z)) (a + (δ : ℂ) * w)) :
    piDs H (fun w => shiftA c u (a + (δ : ℂ) * w)) w = (δ : ℂ) * piDs H u (a + (δ : ℂ) * w) := by
  sorry

end FiniteEnergyPlane
