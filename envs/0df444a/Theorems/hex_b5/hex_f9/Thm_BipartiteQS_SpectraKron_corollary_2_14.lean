-- Prove2me | Theorems.hex_b5.hex_f9.Thm_BipartiteQS_SpectraKron_corollary_2_14
-- name    : BipartiteQS.SpectraKron.corollary_2_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:26:18.091203+00:00
-- url     : https://prove2.me/theorems/b5f9d3ec-6882-58cc-ad26-c2ae2e868b27
-- title:
--   Corollary 2.14 — $\operatorname{Tr}P_X\rho^{\otimes k}\le(k+1)^{d(d+1)/2}\,2^{-k\min_{\lambda\vdash k:\bar\lambda\in\mathcal S}D(\bar\lambda\|r)}$
-- statement:
--   Let $\rho$ be a density operator on $\mathbb C^d$ with spectrum $r=\operatorname{Spec}\rho$, let $\mathcal S\subseteq\mathbb R^d$ be a set of spectra and $k\ge0$, and let $P_X:=\sum_{\lambda\vdash(k,d):\bar\lambda\in\mathcal S}P_\lambda$. Then
--   $$\operatorname{Tr}P_X\rho^{\otimes k}\le(k+1)^{d(d+1)/2}\,2^{-k\min_{\lambda\vdash k:\bar\lambda\in\mathcal S}D(\bar\lambda\|r)},$$
--   with $D$ the Kullback–Leibler distance in bits and the minimum $+\infty$ (and the bound $0$) when no frame qualifies.
--
--   Differences from the source:
--   - reading: exp(−k min D(λ̄‖r)) with D in bits → 2^{−k min D(λ̄‖r)} with D in bits; reason: as in Theorem 2.13, from which the corollary follows by multiplying by the number (< (k+1)^d) of frames
--   - encoding: min over λ ⊢ k with λ̄ ∈ S, S a set of spectra → infimum in [−∞, ∞] over the finitely many λ ⊢ (k, d) with λ̄ ∈ S, S any subset of ℝ^d; +∞ when there is no such frame; reason: a finite infimum is attained, so it is the minimum; frames with more than d rows have P_λ = 0 and D = +∞; when no frame qualifies P_X = 0 and the bound is 0 ≤ 0; only S ∩ {λ̄} matters, so arbitrary S gives the same instances
--   - encoding: Tr P_X ρ^{⊗k} ≤ … (real numbers) → ENNReal.ofReal (Re Tr P_X ρ^{⊗k}) ≤ … in [0, ∞]; reason: the trace is real and nonnegative; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.14, p. 47

import Mathlib
import Definitions.hex_51.hex_0e.Def_BipartiteQS_SpectraKron_Basic

namespace BipartiteQS.SpectraKron

open scoped ENNReal
open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Corollary 2.14, p. 47: if `ρ` is a density operator on `ℂ^d` with spectrum `r = Spec ρ`,
then for every set of spectra `S ⊆ ℝ^d` and every `k`,
`Tr P_X ρ^{⊗k} ≤ (k + 1)^{d(d+1)/2} 2^{−k min_{λ ⊢ k : λ̄ ∈ S} D(λ̄‖r)}`, where
`P_X := ∑_{λ ⊢ (k,d) : λ̄ ∈ S} P_λ` (`estimatorEffect d k S`). The minimum is the infimum over
the finitely many frames `λ ⊢ (k, d)` with `λ̄ ∈ S` in `[-∞, ∞]` (`+∞` when there is none, in which
case `P_X = 0`). -/
theorem corollary_2_14 {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ)
    (hr : IsSpectrumOf ρ r) (S : Set (Fin d → ℝ)) (k : ℕ) :
    ENNReal.ofReal (effectProb (estimatorEffect d k S) (piKron k ρ)) ≤
      ((k : ℝ≥0∞) + 1) ^ ((d : ℝ) * ((d : ℝ) + 1) / 2) *
        pow2 (-((k : EReal) *
          ⨅ (lam : Partition d k) (_ : youngFrac lam ∈ S), FlexRigidity.klDiv (youngFrac lam) r)) := by sorry

end BipartiteQS.SpectraKron
