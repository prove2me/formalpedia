-- Prove2me | Theorems.hex_a0.hex_7b.Thm_TeleMetrology_eq_15
-- name    : TeleMetrology.eq_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:38.735575+00:00
-- url     : https://prove2.me/theorems/a07bb059-214d-5d28-8d55-d13b82289735
-- title:
--   Eq. (15): asymptotic QCB $Q=\inf_s[(\bar n_0+1)^s(\bar n_1+1)^{1-s}-\bar n_0^s\bar n_1^{1-s}]^{-1}$ of two thermal-loss (or amplifier) channels (corrected: amplitudes $\sqrt\eta$, $\sqrt{|1-\eta|}$)
-- statement:
--   Let $\eta\ge0$, $\eta\ne1$, $\bar n_0,\bar n_1\ge0$, and let $\mathcal E_0,\mathcal E_1$ be the single-mode thermal-loss channels ($0\le\eta<1$) or amplifiers ($\eta>1$) with the same gain $\eta$ and thermal noises $\bar n_0,\bar n_1$. Then the quantum Chernoff bound of their Choi-approximating states converges:
--   $$\lim_{\mu\to\infty}Q(\rho^\mu_{\mathcal E_0},\rho^\mu_{\mathcal E_1})=\inf_{s\in(0,1)}\big[(\bar n_0+1)^s(\bar n_1+1)^{1-s}-\bar n_0^s\bar n_1^{1-s}\big]^{-1}.$$
--
--   Differences from the source:
--   - correction: the channel transforms x̂ → ηx̂ + |1 − η|x̂_T + ξ (main text, p. 3) → amplitudes √η and √|1 − η|: V ↦ ηV + |1 − η|(n̄ + 1/2)I, first moments ×√η (IsThermalLossOrAmp); reason: notation slip: Eqs. (74)-(75) fix the amplitudes; no case is excluded
--   - reading: Q = inf_s [ … ]^{-1} (s unspecified) → infimum over s ∈ (0, 1), real powers with 0^s = 0; reason: PDF 19: the infimum is over the open interval (and this fixes n̄_0 = 0, Eq. (129))
--   - generalization: thermal-loss channels with 0 < η < 1 (Sec. VIII, PDF 18) and amplifiers with η > 1 (PDF 19) → every η ≥ 0, η ≠ 1 (η = 0 included); reason: the main text defines the thermal-loss channel for 0 ≤ η < 1 (p. 3); at η = 0 the Choi states are products with thermal states and the same formula holds
--   - encoding: 'we may take the limit and compute Q' → Tendsto of µ ↦ Q(ρ^µ_{E_0}, ρ^µ_{E_1}) to the formula; reason: asserts that the limit exists and equals the formula
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (15), p. 4

import Mathlib
import Definitions.hex_73.hex_7e.Def_TeleMetrology_Gaussian

open Filter Topology
open scoped ENNReal

namespace TeleMetrology

/-- **Eq. (15)**, p. 4 (arXiv:1609.02160v3), with Eq. (122), p. 19: for two thermal-loss channels
(`0 ≤ η < 1`) or two amplifiers (`η > 1`) with the same gain `η` and thermal noises
`n̄₀, n̄₁ ≥ 0`, the quantum Chernoff bound of the Choi-approximating states converges as `µ → ∞`:
`Q(ρ^µ_{E₀}, ρ^µ_{E₁}) → inf_{s ∈ (0,1)} [(n̄₀ + 1)^s (n̄₁ + 1)^{1−s} − n̄₀^s n̄₁^{1−s}]^{−1}`. -/
theorem eq_15 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≠ 1) (n₀ n₁ : ℝ) (hn₀ : 0 ≤ n₀) (hn₁ : 0 ≤ n₁)
    (E₀ E₁ : ℕ → Matrix (Fock 1) (Fock 1) ℂ) (hE₀ : IsThermalLossOrAmp E₀ η n₀)
    (hE₁ : IsThermalLossOrAmp E₁ η n₁) :
    Tendsto (fun mu => qcbOp (choiMu mu E₀) (choiMu mu E₁)) atTop
      (𝓝 (⨅ s : Set.Ioo (0 : ℝ) 1,
        ((n₀ + 1) ^ (s : ℝ) * (n₁ + 1) ^ (1 - (s : ℝ)) - n₀ ^ (s : ℝ) * n₁ ^ (1 - (s : ℝ)))⁻¹)) := by sorry

end TeleMetrology
