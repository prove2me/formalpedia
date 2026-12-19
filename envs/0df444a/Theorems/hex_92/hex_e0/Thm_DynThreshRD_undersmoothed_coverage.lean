-- Prove2me | Theorems.hex_92.hex_e0.Thm_DynThreshRD_undersmoothed_coverage
-- name    : DynThreshRD.undersmoothed_coverage
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:55.715995+00:00
-- url     : https://prove2.me/theorems/92e00a95-027e-50f6-bcbb-10dee355a63e
-- title:
--   Corollary 7 (corrected: n h_n → ∞ and V_RD > 0; kernel not identically zero on [0,1]) — exact asymptotic coverage of undersmoothed Wald intervals
-- statement:
--   Under Assumptions 1-6, with positive bandwidths h_n = o(n^{-1/5}) and n h_n → ∞, V_RD > 0, and, if T = ∞ (so γ < 1), T_n ≥ (3 + ε) log(h_n^{-1}) / log γ^{-1} for all large n for some ε > 0, for every α ∈ (0, 1) the probability that τ_RD lies in [τ̂_RD ± z_{1-α/2} V̂_{RD,n}^{1/2} (n h_n)^{-1/2}] tends to 1 - α, with V̂_{RD,n} as in Proposition 6 and z_q the standard normal quantile.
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
--   - correction: h_n = o(n^{-1/5}) → in addition n h_n → ∞ and V_RD > 0; reason: h_n = 1/n satisfies the printed condition with n h_n = 1, so no CLT holds (the proofs use n h_n → ∞, p. 60, through Theorem 5 and Proposition 6); if V_RD = 0 the studentized statistic is degenerate and the coverage limit need not be 1 - α; excluded cases: bandwidths with n h_n not tending to ∞, and the degenerate case V_RD = 0
--   - encoding: tauhat^R(h) = e_1^T argmin (11) and tau^R_n = e_1^T argmin (B.12) (the argmin need not be unique); tauhat_RD = tauhat^Y/tauhat^A → the tau-coordinate of the least-norm minimizer (selParam of minNormArgmin); the ratio uses Lean's x/0 = 0; reason: a definite selection; all minimizers share tau once the profiled matrix of Lemma C.2 is invertible, which holds for all large n (population) and with probability tending to one (sample); tauhat^A = 0 has vanishing probability
--   - encoding: n IID trajectories from P_{π_c}; →p and →d as n → ∞ → the sample space (ℕ → Obs)^n with the product law sampleLaw M c n; X_n →p x as μ_n{|X_n - x| >= ε} → 0 for every ε > 0 (outer measure on non-measurable events); →d as weak convergence of laws (Mathlib TendstoInDistribution, which includes a.e.-measurability of each statistic); N(0, v) is gaussianReal 0 v (Dirac at 0 if v = 0); reason: the laws of the statistics depend only on the law of the sample, so the canonical product space loses nothing
--   - generalization: the causal parameter tau_RD defined in (6), a ratio of cutoff derivatives → the identified ratio (9), ratio9 = gradSum Y / gradSum A, without the integrability conditions (8); reason: (6) presupposes the cutoff derivatives, which this result does not assume; the proofs target the ratio (9) (pp. 32-33, (B.13)); under (8) Theorem 3 gives (6) = (9), so the statement specializes to the source's
--   - encoding: z_{1-α/2}, V̂^{1/2} → stdNormalQuantile (1 - α/2) = inf{z : Φ(z) ≥ 1 - α/2}, Real.sqrt; reason: for α ∈ (0, 1) the infimum is the quantile; V̂_{RD,n} ≥ 0
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Corollary 7, p. 11

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped Topology

namespace DynThreshRD

/-- Corollary 7, Ghosh and Wager, arXiv:2512.15244v2, p. 11 (corrected: `n h_n → ∞` and
`V_RD > 0`): under Assumptions 1-6 with `h_n = o(n^{-1/5})` and, if `T = ∞`,
`T_n ≥ (3 + ε) log(h_n^{-1}) / log γ^{-1}` for all large `n`, for every `α ∈ (0, 1)`,
`P_{π_c}(τ_RD ∈ [τ̂_RD ± z_{1-α/2} V̂_{RD,n}^{1/2} (n h_n)^{-1/2}]) → 1 - α`. -/
theorem undersmoothed_coverage (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hγ : DiscountOK T γ) (hA3 : Assumption3 M T γ c f) (hA4 : Assumption4 M T γ c f)
    (hA56 : Assumptions56 M T γ c f K) (hTn : ObservedHorizon T Tn) (hpos : ∀ n, 0 < h n)
    (ho : h =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hV : 0 < VRD M T γ c f K)
    (hInf : T = ⊤ → ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
      (3 + ε) * Real.log (h n)⁻¹ / Real.log γ⁻¹ ≤ (Tn n : ℝ))
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    Tendsto (fun n => sampleLaw M c n {D : Sample n |
        ratio9 M T γ c f ∈ Icc
          (tauHatRD γ c K (h n) (Tn n) D - stdNormalQuantile (1 - α / 2) *
            Real.sqrt (VhatRD γ c K (h n) (Tn n) D) / Real.sqrt ((n : ℝ) * h n))
          (tauHatRD γ c K (h n) (Tn n) D + stdNormalQuantile (1 - α / 2) *
            Real.sqrt (VhatRD γ c K (h n) (Tn n) D) / Real.sqrt ((n : ℝ) * h n))})
      atTop (𝓝 (ENNReal.ofReal (1 - α))) := by sorry

end DynThreshRD
