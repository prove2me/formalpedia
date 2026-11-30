-- Prove2me | Theorems.hex_7f.hex_25.Thm_GrossWilsonK3_prop_2_8
-- name    : GrossWilsonK3.prop_2_8
-- status  : Open
-- author  : @sideart314
-- created : 2026-11-29T05:22:02.234771+00:00
-- url     : https://prove2.me/theorems/7f25c46a-2278-54ed-a1a2-5e20c7e30e31
-- title:
--   Proposition 2.8: $S^1$-invariant Ricci-flat metrics collapse to semi-flat behaviour
-- statement:
--   Let $\pi:X\to B$ be an elliptic fibration over the open disc $B$ of radius $R$ in $\mathbb{C}$, with periods $\{1,\tau(y)\}$ where $\tau$ is holomorphic and $\mathrm{Im}\,\tau>0$. Let $B_0\subset B$ be the concentric disc of radius $0<R_0<R$. Let $g_i$ be a sequence of $S^1$-invariant Ricci-flat metrics on $X$ in canonical form, with constant volume form ($\Omega=dx\wedge dy$ fixed), and let $\epsilon_i=\epsilon(g_i)$ be the volume of the fibres. Suppose $\epsilon_i\to0$. Then:
--
--   1. On $\pi^{-1}(B_0)$, $W_i:=W(g_i)\to0$ uniformly as $i\to\infty$.
--   2. On a fixed fibre, with periods $\{1,\tau\}$, $\epsilon_i^{-1}\,W_i\,\mathrm{Im}\,\tau\to1$ uniformly as $i\to\infty$.
--
--   This is a local version of the convergence to a semi-flat metric: for the semi-flat metric, $W=\epsilon/\mathrm{Im}\,\tau$ exactly.
--
--   **Formalization Note** $X$ is modelled as $(B\times\mathbb{C})/(\mathbb{Z}+\tau(y)\mathbb{Z})$ in canonical coordinates, with all $g_i$ in canonical form for the same coordinates (this is where the constant volume form is used). The fibre volume hypothesis is imposed on every fibre over $B$.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §2, Proposition 2.8 (p. 18)

import Mathlib
import Definitions.hex_ea.hex_89.Def_GrossWilsonK3_CanonicalCoords

open Filter Topology

namespace GrossWilsonK3

theorem prop_2_8 (R R₀ : ℝ) (hR₀ : 0 < R₀) (hR : R₀ < R) (τ : ℂ → ℂ)
    (hτ : DifferentiableOn ℂ τ (Metric.ball 0 R))
    (hτim : ∀ y ∈ Metric.ball (0 : ℂ) R, 0 < (τ y).im)
    (W : ℕ → C2 → ℝ) (b : ℕ → C2 → ℂ) (ε : ℕ → ℝ)
    (hg : ∀ i, IsS1InvRicciFlatCanonical R τ (W i) (b i))
    (hvol : ∀ i, ∀ y ∈ Metric.ball (0 : ℂ) R, canonFibreVolume τ (W i) y = ε i)
    (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn W (fun _ => 0) atTop (tubeOver R₀) ∧
      ∀ y₀ ∈ Metric.ball (0 : ℂ) R,
        TendstoUniformly (fun i (x : ℂ) => (ε i)⁻¹ * W i (x, y₀) * (τ y₀).im) (fun _ => 1)
          atTop := by
  sorry

end GrossWilsonK3
