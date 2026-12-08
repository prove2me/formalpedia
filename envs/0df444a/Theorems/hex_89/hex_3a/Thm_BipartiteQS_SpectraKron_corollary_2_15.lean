-- Prove2me | Theorems.hex_89.hex_3a.Thm_BipartiteQS_SpectraKron_corollary_2_15
-- name    : BipartiteQS.SpectraKron.corollary_2_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:26:18.150906+00:00
-- url     : https://prove2.me/theorems/893a031b-dfbb-5004-a749-9fd8726f316c
-- title:
--   Corollary 2.15 — $\operatorname{Tr}P_X\rho^{\otimes k}>1-\delta$ for all $k\ge k_0(\epsilon,\delta)$, $P_X=\sum_{\bar\lambda\in\mathcal B_\epsilon(r)}P_\lambda$
-- statement:
--   Let $\rho$ be a state on $\mathbb C^d$ with spectrum $r=\operatorname{Spec}\rho$, let $\epsilon,\delta>0$, and let $P_X:=\sum_{\lambda\vdash(k,d):\bar\lambda\in\mathcal B_\epsilon(r)}P_\lambda$ with $\mathcal B_\epsilon(r)=\{r':\sum_i|r'_i-r_i|<\epsilon\}$. Then there exists $k_0\equiv k_0(\epsilon,\delta)>0$ such that for all $k\ge k_0$,
--   $$\operatorname{Tr}P_X\rho^{\otimes k}>1-\delta.$$
--
--   Differences from the source:
--   - reading: ε, δ > 0 "small numbers" → every ε > 0 and δ > 0; reason: "small" is not a hypothesis; the statement holds (and is stated) for all positive ε, δ
--   - encoding: λ ⊢ k with λ̄ ∈ B_ε(r) → λ ⊢ (k, d) with λ̄ ∈ B_ε(r) (published estimatorEffect); reason: P_λ = 0 on (ℂ^d)^{⊗k} for frames with more than d rows; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.15, p. 48

import Mathlib
import Definitions.hex_51.hex_0e.Def_BipartiteQS_SpectraKron_Basic

namespace BipartiteQS.SpectraKron

open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Corollary 2.15, p. 48: let `ρ` be a state on `ℂ^d` with spectrum `r = Spec ρ`, let
`ε, δ > 0`, and let `P_X := ∑_{λ ⊢ (k,d) : λ̄ ∈ B_ε(r)} P_λ`. Then there is `k₀ = k₀(ε, δ) > 0` such
that `Tr P_X ρ^{⊗k} > 1 − δ` for all `k ≥ k₀`. -/
theorem corollary_2_15 {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ)
    (hr : IsSpectrumOf ρ r) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      1 - δ < effectProb (estimatorEffect d k (epsBall ε r)) (piKron k ρ) := by sorry

end BipartiteQS.SpectraKron
