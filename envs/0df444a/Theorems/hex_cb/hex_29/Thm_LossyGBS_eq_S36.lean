-- Prove2me | Theorems.hex_cb.hex_29.Thm_LossyGBS_eq_S36
-- name    : LossyGBS.eq_S36
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:50.191303+00:00
-- url     : https://prove2.me/theorems/cb29bfb6-5cc0-5517-8270-41e745b04741
-- title:
--   Eq. (S36) — the cubic order is attained: $\mathrm{TV}(P,Q_G)\ge1-e^{-\tilde c_rN\eta^3}$ for $V=I$, with (S34)–(S35)
-- statement:
--   Fix $r>0$ and take the identity interferometer $V=I$ with $M=N$, so that the modes factorize. Put
--   $$A_r=n_0^3+\tfrac32n_0m_0^2,\quad n_1=2n_0+\frac{m_0^2}{n_0},\quad m_1=3m_0,\quad n_2=2n_1+\frac{m_1^2}{n_1},\quad B_r=\frac{n_0n_1n_2}{6}.$$
--
--   1. **(S34)** For one mode, the exact probability of three counts and the centered sampler's probability of three counts satisfy, as $\eta\to0^+$,
--   $$p_\eta(3)=A_r\eta^3+O_r(\eta^4),\qquad q_\eta(3)=B_r\eta^3+O_r(\eta^4).$$
--   2. **(S35)**
--   $$B_r-A_r=2n_0^3+2n_0^2+\frac{n_0}{3}>0 .$$
--   3. **(S36)** There are $\tilde c_r>0$ and $\eta_1>0$ such that for every $N\ge1$ and $0<\eta\le\eta_1$,
--   $$\mathrm{TV}(P_{\eta,I},Q_G)\ge1-e^{-\tilde c_rN\eta^3}.$$
--
--   So the order $N\eta^3$ in Theorem 2 cannot be improved for the centered reset rule.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: Q_G: stop with probability S_K(∞), else invert S_K(t) = ξ for ξ uniform on (S_K(∞), 1), flow, choose i ∝ λ_i, reset → samplerLaw: recursion on the number of clicks, next click at time t in output i with density S_K(t) λ_i(F_t K), then reset; output n after exactly |n| clicks; reason: −d/dt S_K(t) = S_K(t) ∑ᵢ λᵢ(F_t K) because ∑ᵢ Πᵢ = I, so the two descriptions give the same law of the counts
--   - reading: O_r(η⁴); for sufficiently small η and some c̃_r > 0 → IsBigO as η → 0⁺ for fixed r; ∃ c̃ > 0 ∃ η₁ > 0 ∀ N ≥ 1 ∀ η ∈ (0, η₁]; reason: r is fixed; the thresholds do not depend on N, as the product over N independent modes requires
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eqs. (S34)–(S36), SM p. 6 (PDF 12), Sec. SIII B

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S36)** with **(S34)**, **(S35)** (the cubic order is attained; arXiv:2610.06526v1, SM p. 6,
PDF 12).  Fix `r > 0`; take `V = I` (`M = N`), so the modes factorize.
1. (S34) For one mode, the exact probability of three counts is `p_η(3) = A_r η³ + O_r(η⁴)` and the
   centered sampler's is `q_η(3) = B_r η³ + O_r(η⁴)` as `η → 0⁺`, `A_r = n₀³ + (3/2)n₀m₀²`,
   `B_r = n₀n₁n₂/6`.
2. (S35) `B_r − A_r = 2n₀³ + 2n₀² + n₀/3`.
3. (S36) There are `c̃_r > 0` and `η₁ > 0` such that for every `N ≥ 1` and `0 < η ≤ η₁`,
   `TV(P_{η,I}, Q_G) ≥ 1 − e^{−c̃_r N η³}`. -/
theorem eq_S36 (r : ℝ) (hr : 0 < r) :
    (fun η : ℝ => targetLaw r η (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => 3) - cubicA r * η ^ 3)
        =O[𝓝[>] 0] (fun η : ℝ => η ^ 4) ∧
    (fun η : ℝ => QG r η (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => 3) - cubicB r * η ^ 3)
        =O[𝓝[>] 0] (fun η : ℝ => η ^ 4) ∧
    cubicB r - cubicA r = 2 * n0 r ^ 3 + 2 * n0 r ^ 2 + n0 r / 3 ∧
    ∃ c : ℝ, 0 < c ∧ ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ENNReal.ofReal (1 - Real.exp (-(c * N * η ^ 3))) ≤
        tvDist (targetLaw r η (1 : Matrix (Fin N) (Fin N) ℂ))
          (QG r η (1 : Matrix (Fin N) (Fin N) ℂ)) := by sorry

end LossyGBS
