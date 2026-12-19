-- Prove2me | Theorems.hex_53.hex_a0.Thm_DynThreshRD_second_order_bias_v2
-- name    : DynThreshRD.second_order_bias_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T19:42:27.35956+00:00
-- url     : https://prove2.me/theorems/53a0e93b-02ca-56ea-abf5-c180ce212530
-- title:
--   Lemma C.5 (corrected: (B.13) normalisation; (T_n+1)γ^{T_n+1} = o(h_n^3) if T = ∞; kernel not identically zero on [0,1]; integrable envelope for ∂²(Q f)/∂z²) — second-order bias expansion
-- statement:
--   Assume (J) for some $\eta>0$, the products $g_t(s,z,a)=Q^R_{c,t}(s,z,a)\,f_t(z\mid s)$ ($R\in\{Y,A\}$, $a=0,1$) have second derivatives in $z$ on $[c-\eta,c+\eta]$ bounded by measurable envelopes $B_{g'',t}(s)$ with $\sum_{t=0}^T\gamma^tE_{\pi_c}[B_{g'',t}(S_t)]<\infty$. Under this and the assumptions of Theorem 5 (only its population part is needed: Assumptions 1-6, h_n = O(n^{-1/5}) and, if T = ∞, the horizon condition together with (T_n+1)γ^{T_n+1} = o(h_n^3)), for R ∈ {Y, A}, τ^R_n - τ^R = (h_n^2/2) ξ_1 (μ''_{R,1}(c) - μ''_{R,0}(c)) + o(h_n^2), with ξ_1 = (κ_2^2 - κ_1κ_3)/(κ_0κ_2 - κ_1^2), κ_j = ∫_0^1 u^j K(u) du and μ_{R,a} as in (C.27).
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
--   - correction: h_n = O(n^{-1/5}) (and, if T = ∞, T_n >= (3/5 + ε) log n / log γ^{-1}) → in addition, if T = ∞, (T_n+1)γ^{T_n+1} = o(h_n^3); reason: for T = ∞ the proof bounds the horizon-truncation error by a multiple of (T_n+1)γ^{T_n+1}/h_n and uses (T_n+1)γ^{T_n+1} = o(h_n^3) (p. 49), which the printed conditions imply only when h_n is not much smaller than n^{-1/5}; counterexample to the printed lemma: T = ∞, Z_t i.i.d. with a smooth density around c, Y_t = ∑_{m <= t} ρ^m A_{t-m} with 0 < ρ < 1, T_n at the printed lower bound and h_n = n^{-1/2}: the Q-jumps do not depend on z or t, so τ^Y_n - τ^Y is the truncation error, of order γ^{T_n} ≍ n^{-3/5-ε}, not o(h_n^2) = o(n^{-1}); excluded cases: for T = ∞, sequences with (T_n+1)γ^{T_n+1} not o(h_n^3); no condition is added for finite T (this deterministic expansion does not need n h_n → ∞)
--   - correction: (B.13): tau^R := -(∂/∂c) V^R(π_c) = E[∑_t γ^t (Q^R_{c,t}(S_t,c,1) - Q^R_{c,t}(S_t,c,0)) f_t(c|S_t)] / E[∑_t γ^t f_t(c|S_t)] → tau^R := Δmu_R(c), the printed ratio (tauR = dmu R c); reason: by Theorem 3, -(∂/∂c) V^R(π_c) is the numerator alone, so the first equality is off by the factor F(c) = E[∑_t γ^t f_t(c|S_t)]; Lemma C.3 and the proof of Theorem 5 (p. 33, tau^R = Δmu_R(c)) use the ratio; excluded cases: none
--   - encoding: tauhat^R(h) = e_1^T argmin (11) and tau^R_n = e_1^T argmin (B.12) (the argmin need not be unique); tauhat_RD = tauhat^Y/tauhat^A → the tau-coordinate of the least-norm minimizer (selParam of minNormArgmin); the ratio uses Lean's x/0 = 0; reason: a definite selection; all minimizers share tau once the profiled matrix of Lemma C.2 is invertible, which holds for all large n (population) and with probability tending to one (sample); tauhat^A = 0 has vanishing probability
--   - encoding: Δmu''_R(c) → iteratedDeriv 2 (mu_{R,1}) c - iteratedDeriv 2 (mu_{R,0}) c; reason: equal to (Δmu_R)''(c) when both functions are twice differentiable at c, which Assumption 6 provides
--   - correction: Assumption 6 (envelopes B_{Q'',t}, B_{f'',t} with ∑_t γ^t E[B_{Q'',t} B_{f'',t}] < ∞) → in addition the joint envelope (J) for the second derivative of g_t = Q^R_{c,t} f_t (JointSecondDerivEnvelope); reason: this is a correction of the printed statement. The proof of Lemma C.5 (p. 49) asserts that g_t has a second derivative bounded by an integrable envelope, but ∂²g_t/∂z² contains Q ∂²f_t/∂z², and Assumption 6 does not make E[|Q| |∂²f_t/∂z²|] finite. Counterexample to the printed statement (machine-checked): T = 1, a Pareto(5/2) outcome Y_0, Y_1 = |Y_0|^{9/8} 1{Y_0 > 0}, and a density of Z_1 with a smooth perturbation of size about |Y_0|^{-1/8}, of the sign of Y_0, at distance 1/|Y_0| from the cutoff; Assumptions 3-6 hold, but z ↦ E[Y_1 f_1(z | S_1)] has a term in (z - c)_+^{3/2}, and τ^Y_n - τ^Y is of exact order h_n^{3/2}, not h_n^2; excluded cases: models in which no such integrable envelope exists
--
--   **Formalization Note.** This statement supersedes `DynThreshRD.second_order_bias`, which was disproved by a heavy-tailed two-period model. It adds the joint envelope condition (J). The new conditions are in `Def_DynThreshRD_Conditions_v2` (`Thm5PopConditions_v2`); everything else is unchanged. The statement is open.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma C.5, p. 48

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Asymptotics

namespace DynThreshRD

/-- Lemma C.5, Ghosh and Wager, arXiv:2512.15244v2, p. 48 (corrected normalisation of (B.13);
`(T_n+1)γ^{T_n+1} = o(h_n^3)` added when `T = ∞`): under the assumptions of Theorem 5,
`τ^R_n - τ^R = (h_n^2/2) ξ_1 (μ''_{R,1}(c) - μ''_{R,0}(c)) + o(h_n^2)`.

**Second correction (`Thm5PopConditions_v2`).** Added: the joint envelope
`JointSecondDerivEnvelope` — for some `η > 0`, `z ↦ Q^R_{c,t}(s, z, a) f_t(z | s)` has a second
derivative on `[c - η, c + η]` bounded by a measurable `B_{g'',t}(s)` with
`∑_t γ^t E[B_{g'',t}(S_t)] < ∞`. This is the envelope the proof of Lemma C.5 (p. 49) asserts;
Assumption 6 bounds `Q''` and `f''` separately and does not control `E[|Q| |f''|]`. Without it a
heavy-tailed two-period model satisfies every assumption while `τ^Y_n - τ^Y` is of order
`h_n^{3/2}`.
Supersedes `DynThreshRD.second_order_bias`. -/
theorem second_order_bias_v2 (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5PopConditions_v2 M T γ c f K h Tn) (R : Resp) :
    (fun n => popTau M γ c K (h n) (Tn n) R - tauR M T γ c f R -
        h n ^ 2 / 2 * xi1 K * dmu2 M T γ c f R) =o[atTop] (fun n => h n ^ 2) := by sorry

end DynThreshRD
