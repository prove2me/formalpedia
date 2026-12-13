-- Prove2me | Theorems.hex_b8.hex_fe.Thm_CatalyticLorenzRE_lemma_22
-- name    : CatalyticLorenzRE.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:38.714619+00:00
-- url     : https://prove2.me/theorems/b8fe5038-9666-5770-9320-d3d61680e897
-- title:
--   Lemma 22 — hockey-stick curves are stop-loss transforms of the layer-cake measure (H.3), (H.4)
-- statement:
--   **Lemma 22.** Let $\rho,\sigma$ be finite-dimensional states. The layer-cake measure $d\mu_{\rho,\sigma}$ exists (a probability measure on $[0,\infty)$ with $\mu((r,\infty))=\operatorname{Tr}[\sigma\{\rho>r\sigma\}]$ for $r>0$ and the remaining mass at $0$), and for every $\gamma\ge0$ the function $r\mapsto(r-\gamma)_+$ is $\mu$-integrable, and: if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ then $E_\gamma(\rho\|\sigma)=\int_0^\infty(r-\gamma)_+d\mu_{\rho,\sigma}(r)$ (H.3); for a general pair $E_\gamma(\rho\|\sigma)=\operatorname{Tr}[\rho(I-\Pi_\sigma)]+\int_0^\infty(r-\gamma)_+d\mu_{\rho,\sigma}(r)$ (H.4), $\Pi_\sigma$ the support projection of $\sigma$.
--
--   Differences from the source:
--   - reading: dµ_{ρ,σ}: the positive Stieltjes measure on [0,∞) with tail −µ_{ρ,σ}(r) = Tr[σ{ρ > rσ}] for r > 0 and "the remaining mass, if any, placed at the origin" (H.1)-(H.2) → `IsLayerCake A μ`: a probability measure with μ(Iio 0) = 0 and μ(Ioi r) = Tr[σ{ρ > rσ}] for r > 0; reason: "remaining mass" read relative to total mass 1 = Tr σ (the measure has mean E₀ = 1 in the support case, p. 36); tail and total mass determine the measure
--   - generalization: the identities (H.3), (H.4) (the paper notes the integral is finite, (H.14)) → adds conjuncts: such a measure exists, and (r − γ)₊ is integrable; reason: the existence and finiteness the paper uses are stated explicitly, so the Bochner integral is the paper's integral; the identities are unchanged
--   - encoding: {ρ > rσ}, Π_σ → spectral projections by the continuous functional calculus of the indicator of (0,∞), resp. of x ≠ 0; reason: spectra are finite, so these are the spectral projections
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 22, p. 35

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 22** (Hockey-stick divergences as stop-loss transforms; arXiv:2607.01712v4, Lemma 22 and
(H.1)-(H.4), p. 35). For finite-dimensional states `ρ, σ` the layer-cake measure `dµ_{ρ,σ}` exists,
and for every `γ ⩾ 0`: if `supp ρ ⊆ supp σ` then `E_γ(ρ‖σ) = ∫₀^∞ (r - γ)₊ dµ_{ρ,σ}(r)` (H.3); for a
general pair `E_γ(ρ‖σ) = Tr[ρ(I - Π_σ)] + ∫₀^∞ (r - γ)₊ dµ_{ρ,σ}(r)` (H.4), `Π_σ` the support
projection of `σ` (the integrals being finite). -/
theorem lemma_22 (A : Pair) (hA : A.IsState) :
    (∃ μ : Measure ℝ, IsLayerCake A μ) ∧
    ∀ μ : Measure ℝ, IsLayerCake A μ → ∀ γ : ℝ, 0 ≤ γ →
      Integrable (fun r => max (r - γ) 0) μ ∧
      (SuppLE A.ρ A.σ → A.hockey γ = ∫ r, max (r - γ) 0 ∂μ) ∧
      A.hockey γ = (A.ρ * (1 - suppProj A.σ)).trace.re + ∫ r, max (r - γ) 0 ∂μ := by sorry

end CatalyticLorenzRE
