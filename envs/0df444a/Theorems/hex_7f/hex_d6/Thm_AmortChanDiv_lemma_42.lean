-- Prove2me | Theorems.hex_7f.hex_d6.Thm_AmortChanDiv_lemma_42
-- name    : AmortChanDiv.lemma_42
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:41.202483+00:00
-- url     : https://prove2.me/theorems/7fd6023b-43b8-55ab-be8a-a15fe39d5208
-- title:
--   Lemma 42 — data-processed triangle inequality for the Hilbert $\alpha$-divergence
-- statement:
--   For a positive trace-preserving linear map $P_{A\to B}$ (not necessarily completely positive), states $\rho_A,\sigma_A,\omega_B$ and every $\alpha\ge1$: $H_\alpha(P(\rho)\|\omega)\le H_\alpha(\rho\|\sigma)+H_\alpha(P(\sigma)\|\omega)$ (A5).
--
--   Differences from the source:
--   - reading: H_α defined by (A1) "for α ≥ 1", where α/(α−1) is undefined at α = 1 → hilbertDiv 1 ρ σ = ‖ρ − σ‖₁/(2 ln 2), the limit (A3); reason: the proof treats α = 1 through (A3) (p. 47)
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 42, p. 47

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 42** (Data-processed triangle inequality, p. 47). For a positive trace-preserving map
`P_{A→B}`, states `ρ_A, σ_A, ω_B` and every `α ≥ 1`:
`H_α(P(ρ)‖ω) ≤ H_α(ρ‖σ) + H_α(P(σ)‖ω)` (A5). -/
theorem lemma_42 (P : MatrixMap a b ℂ) (hP : P.IsPositive) (hTP : P.IsTracePreserving)
    (ρ σ : Matrix a a ℂ) (ω : Matrix b b ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (hω : IsDensity ω)
    (α : ℝ) (hα : 1 ≤ α) :
    hilbertDiv α (P ρ) ω ≤ hilbertDiv α ρ σ + hilbertDiv α (P σ) ω := by sorry

end AmortChanDiv
