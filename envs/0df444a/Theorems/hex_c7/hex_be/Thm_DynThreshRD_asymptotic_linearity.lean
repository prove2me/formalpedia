-- Prove2me | Theorems.hex_c7.hex_be.Thm_DynThreshRD_asymptotic_linearity
-- name    : DynThreshRD.asymptotic_linearity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:25.9155+00:00
-- url     : https://prove2.me/theorems/c7be5211-3dc6-5450-99a2-b15ff5a04f28
-- title:
--   Lemma C.6 (corrected: n h_n → ∞, (T_n+1)γ^{T_n+1} = o(h_n^3) if T = ∞; kernel not identically zero on [0,1]) — asymptotic linearity of the empirical optimizers
-- statement:
--   Under the assumptions of Theorem 5, for R ∈ {Y, A}: √(n h_n)(τ̂^R_n - τ^R_n) = n^{-1/2} ∑_{i=1}^n ψ^R_{n,i} + o_p(1), with ψ^R_{n,i} = √h_n e_1^T M_n^{-1} ∑_{t=0}^{T_n} γ^t K_{h_n}(Z_{i,t}){X_{i,t}(h_n) - μ_t(h_n)}{Γ^R_{i,t} - α^R_{n,t} - (ζ^R_n)^T X_{i,t}(h_n)}; E_{π_c}[ψ^R_{n,i}] = 0; and M_n = F(c) M + O(h_n) entrywise, with M = [[κ_0, κ_1, κ_1], [κ_1, 2κ_2, κ_2], [κ_1, κ_2, κ_2]] - (2κ_0)^{-1}(κ_0, 0, κ_1)^T(κ_0, 0, κ_1) and F(z) = ∑_t γ^t E[f_t(z|S_t)].
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: conditional on S_t and Z_t > -∞, Z_t has a density f*_t(·|S_t), continuous at c almost surely; f_t := f*_t P(Z_t > -∞ | S_t) → f t s is a density of the restriction to ℝ of P[Z_t ∈ · | S_t = s] for every period t <= T and every history s (so f_t = f*_t P(Z_t > -∞ | s), the sub-probability density), and f t (S_t) is continuous at c for almost every history under π_c; reason: the suprema over all histories s_t in (8) and the use of f_t at histories reached under other cutoffs c' require f_t(·|s) at every history; the paper writes f_t(·|s) as a function of s throughout
--   - encoding: conditions stated for all t >= 0 → conditions stated for every period t <= T (all t when T = ∞); reason: periods after a finite horizon do not exist in the source model; in the Lean model they are an irrelevant extension
--   - correction: Assumption 5 (i): the kernel K is continuous, supported on [-1, 1], and not identically zero → K continuous, nonnegative, supported on [-1, 1], and not identically zero on [0, 1]; reason: K enters only through K(|Z - c|/h); a K vanishing on [0, 1] but not on [-1, 0) (e.g. a tent supported on [-1, -1/2]) gives all weights zero, so the regression (11) is degenerate, tauhat_RD is 0/0 and kappa_j = 0 makes xi_1, xi_2 undefined, and the result fails; the proofs use kappa_0 > 0 and kappa_0 kappa_2 - kappa_1^2 > 0 (pp. 40-41); excluded cases: K with K(|u|) = 0 for all u
--   - reading: Γ^R_t inside the population conditional moments m^R_{2,t}, the cross-moments of Assumption 6 and V_GH → the full future sum ∑_{j=0}^{T-t} γ^j R_{t+j} (retFrom), with m^R_{2,t} taken in [0, ∞] (continuity at c in the topology of [0, ∞]); reason: these population quantities are not indexed by n; the proof of Lemma C.1 (p. 38) uses Γ^R_{t,∞} with Q^R_{c,t} = E[Γ^R_{t,∞} | S_t, Z_t, A_t]; the [0, ∞]-valued moment has no junk value
--   - encoding: Assumption 6: second derivatives 'in [c - η, c + η]' and envelopes; the η of Assumption 6 and of Assumption 5 → differentiability of the function and of its within-interval derivative on Icc (c - η) (c + η) (one-sided at the end points), envelopes for the within-interval second derivatives; Assumptions 5 and 6 each with their own η and Assumption 6 using Assumption 5's envelopes B_{f,t}, B_{m2,t}; summability conditions as [0, ∞]-valued sums; reason: a single η is obtained by taking the smaller one; the [0, ∞]-valued sums carry no junk value
--   - encoding: weights K(|Z_{i,t} - c|/h) and regressors Z_{i,t} - c → weight 0 at Z_{i,t} = -∞ (kw), regressor (Z_{i,t}).toReal - c; reason: K is supported on [-1, 1], so K(∞) = 0; the regressor is multiplied by a zero weight at Z = -∞
--   - correction: h_n = O(n^{-1/5}) (and, if T = ∞, T_n >= (3/5 + ε) log n / log γ^{-1}) → in addition n h_n → ∞, and, if T = ∞, (T_n+1)γ^{T_n+1} = o(h_n^3); reason: h_n = 1/n satisfies the printed condition but n h_n = 1, so the estimator does not concentrate and no CLT holds; the proofs use 'since nh_n → ∞' (p. 60) and Lemma C.4 under Theorem 4's conditions; for T = ∞ the proofs use the truncation bound (T_n+1)γ^{T_n+1} = o(h_n^3) (p. 49, through Lemma C.5; with n h_n → ∞ it also gives the bound (T_n+1)γ^{T_n+1}/√h_n → 0 of pp. 59-60), which the printed conditions imply only when h_n is not much smaller than n^{-1/5}; without such a condition the clause M_n = F(c) M + O(h_n) of Lemma C.6 fails (the omitted tail ∑_{t>T_n} γ^t E[f_t(c|S_t)] M is of order γ^{T_n} ≍ n^{-3/5-ε}, not O(h_n) for h_n = n^{-9/10}); excluded cases: bandwidths with n h_n not tending to ∞, and for T = ∞ sequences with (T_n+1)γ^{T_n+1} not o(h_n^3)
--   - encoding: tauhat^R(h) = e_1^T argmin (11) and tau^R_n = e_1^T argmin (B.12) (the argmin need not be unique); tauhat_RD = tauhat^Y/tauhat^A → the tau-coordinate of the least-norm minimizer (selParam of minNormArgmin); the ratio uses Lean's x/0 = 0; reason: a definite selection; all minimizers share tau once the profiled matrix of Lemma C.2 is invertible, which holds for all large n (population) and with probability tending to one (sample); tauhat^A = 0 has vanishing probability
--   - encoding: n IID trajectories from P_{π_c}; →p and →d as n → ∞ → the sample space (ℕ → Obs)^n with the product law sampleLaw M c n; X_n →p x as μ_n{|X_n - x| >= ε} → 0 for every ε > 0 (outer measure on non-measurable events); →d as weak convergence of laws (Mathlib TendstoInDistribution, which includes a.e.-measurability of each statistic); N(0, v) is gaussianReal 0 v (Dirac at 0 if v = 0); reason: the laws of the statistics depend only on the law of the sample, so the canonical product space loses nothing
--   - encoding: M_n^{-1}, and α^R_{n,t} and μ_t(h) 'zero if the denominator is zero'; E[ψ^R_{n,i}] = 0 → Lean's matrix inverse (zero for a singular matrix, so ψ^R_{n,i} = 0 then), fallback value 0; the mean-zero identity for every n; reason: M_n is invertible for all large n (Lemma C.2), where these are the printed objects; the mean-zero identity holds trivially in the singular case
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma C.6, p. 53

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Asymptotics

namespace DynThreshRD

/-- Lemma C.6, Ghosh and Wager, arXiv:2512.15244v2, pp. 53-54 (corrected Theorem 5
conditions): under the assumptions of Theorem 5,
`√(n h_n)(τ̂^R_n - τ^R_n) = n^{-1/2} ∑_i ψ^R_{n,i} + o_p(1)`, `E_{π_c}[ψ^R_{n,i}] = 0`, and
`M_n = F(c) M + O(h_n)` with the explicit `3 × 3` matrix `M`. -/
theorem asymptotic_linearity (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions M T γ c f K h Tn) (R : Resp) :
    ConvInProb (sampleLaw M c)
      (fun n D => Real.sqrt ((n : ℝ) * h n) *
          (tauHat γ c K (h n) (Tn n) R D - popTau M γ c K (h n) (Tn n) R) -
        1 / Real.sqrt (n : ℝ) * ∑ i, psiN M γ c K (h n) (Tn n) R (D i)) 0 ∧
    (∀ n, ∫ ω, psiN M γ c K (h n) (Tn n) R ω ∂(law M c) = 0) ∧
    ∀ a b : Fin 3,
      (fun n => Mpop M γ c K (h n) (Tn n) a b - Fdens M T γ c f c * Mlim K a b) =O[atTop] h := by sorry

end DynThreshRD
