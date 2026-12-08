-- Prove2me | Theorems.hex_c5.hex_bf.Thm_CoherentZThreshold_eq_133_134
-- name    : CoherentZThreshold.eq_133_134
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:39.195545+00:00
-- url     : https://prove2.me/theorems/c5bf9610-9649-573e-88e9-8b543964e0a4
-- title:
--   Eqs. (133)–(134): convergence of the cluster expansion, $\Xi_{\alpha|\mu}=e^{L_{\alpha|\mu}}$, and the cluster-sum bound
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. Let $\Delta\ge1$ bound the maximum degree of $\mathcal G_X$ and $b>0$ satisfy (128). Then
--   1. for all $\alpha,\mu,\mathbf x$ the cluster series (121) converges absolutely and $\Xi_{\alpha|\mu}(\mathbf x)=\exp(L_{\alpha|\mu}(\mathbf x))$ (133);
--   2. the majorant series below converge, and
--   $$\sum_{m\ge1}\frac1{m!}\sum_{\gamma_1..\gamma_m}|\phi^T|\prod_{a=1}^mz_{\gamma_a}\le\sum_{\gamma_1}z_{\gamma_1}\sum_{m\ge1}\frac1{(m-1)!}\sum_{\gamma_2..\gamma_m}|\phi^T(\gamma_1,\dots,\gamma_m)|\prod_{a=2}^mz_{\gamma_a}\le\sum_\gamma z_\gamma e^{|\gamma|}\le n\frac{x_b}{1-e\Delta x_b}\quad(134).$$
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: "$\Delta\ge1$ an upper bound on the maximum degree of $\mathcal G_X$" → a real $\Delta\ge1$ with $\deg(j)\le\Delta$ for every $j$; reason: the same condition; a natural-number bound is a special case
--   - encoding: the double series $\sum_{m\ge1}\frac1{m!}\sum_{\gamma_1,\dots,\gamma_m}$ (121), (134) → a `tsum` over all ordered tuples of length $\ge1$ (the published `clusterSeries`), with absolute summability stated; reason: for an absolutely convergent series the regrouping does not change the sum
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eqs. (133)–(134), p. 15

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eqs. (133)–(134)** (p. 15). Under (128): for all `α, µ, x` the cluster series (121) converges
absolutely and `Ξ_{α|µ}(x) = exp(L_{α|µ}(x))` (133); and the majorant cluster sum satisfies
`Σ_{m≥1} (1/m!) Σ_{γ₁..γ_m} |φ^T| ∏_a z_{γ_a} ≤ Σ_{γ₁} z_{γ₁} Σ_{m≥1} (1/(m−1)!) Σ_{γ₂..γ_m} |φ^T| ∏_{a≥2} z_{γ_a}
≤ Σ_γ z_γ e^{|γ|} ≤ n x_b/(1 − e∆x_b)` (134), all series being summable. -/
theorem eq_133_134 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b)
    (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) :
    (∀ (α μ : F2Vec k) (x : F2Vec mX),
      Summable (fun Γ : RandKSATSample.Main.ClusterLabel (Polymer C.HX) =>
        ‖RandKSATSample.Main.clusterTerm (Incompatible C.HX)
          (fun γ => activity C θ α μ γ.1 x) Γ‖) ∧
      Xi C θ α μ x = Complex.exp (clusterL C θ α μ x)) ∧
    Summable (clusterAbsTerm C.HX (fun γ => zMaj θ b γ.1)) ∧
    (∀ γ₁ : Polymer C.HX, Summable (fun ℓ' : ℕ =>
      RandKSATSample.Main.pinnedTerm (Incompatible C.HX) (fun γ => zMaj θ b γ.1) γ₁ ℓ')) ∧
    ∑' Γ, clusterAbsTerm C.HX (fun γ => zMaj θ b γ.1) Γ ≤
      ∑ γ₁ : Polymer C.HX, zMaj θ b γ₁.1 *
        ∑' ℓ' : ℕ, RandKSATSample.Main.pinnedTerm (Incompatible C.HX) (fun γ => zMaj θ b γ.1) γ₁ ℓ' ∧
    ∑ γ₁ : Polymer C.HX, zMaj θ b γ₁.1 *
        ∑' ℓ' : ℕ, RandKSATSample.Main.pinnedTerm (Incompatible C.HX) (fun γ => zMaj θ b γ.1) γ₁ ℓ' ≤
      ∑ γ : Polymer C.HX, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) ∧
    ∑ γ : Polymer C.HX, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) ≤
      (n : ℝ) * (xb θ b / (1 - Real.exp 1 * Δ * xb θ b)) := by sorry

end CoherentZThreshold
