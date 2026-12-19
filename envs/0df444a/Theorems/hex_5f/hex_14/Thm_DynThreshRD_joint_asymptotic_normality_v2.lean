-- Prove2me | Theorems.hex_5f.hex_14.Thm_DynThreshRD_joint_asymptotic_normality_v2
-- name    : DynThreshRD.joint_asymptotic_normality_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T19:44:10.088033+00:00
-- url     : https://prove2.me/theorems/5f14041b-57a4-54ce-8710-ba0e01670461
-- title:
--   Lemma C.7 (corrected: (B.13); n h_n → ∞; (T_n+1)γ^{T_n+1} = o(h_n^3) if T = ∞; kernel; envelope for ∂²(Qf)/∂z²; uniformly integrable second moments) — joint asymptotic normality
-- statement:
--   Assume Assumptions 1-6 and two further conditions: (J) for some $\eta>0$, the products $g_t(s,z,a)=Q^R_{c,t}(s,z,a)\,f_t(z\mid s)$ ($R\in\{Y,A\}$, $a=0,1$) have second derivatives in $z$ on $[c-\eta,c+\eta]$ bounded by measurable envelopes $B_{g'',t}(s)$ with $\sum_{t=0}^T\gamma^tE_{\pi_c}[B_{g'',t}(S_t)]<\infty$; (U) for some $\eta>0$, every $t$, almost every history $s$ and $a=0,1$, $\sup_{|z-c|\le\eta}E_{\pi_c}[(\Gamma^Y_t)^2\,1\{|\Gamma^Y_t|>b\}\mid S_t=s,Z_t=z,A_t=a]\to0$ as $b\to\infty$. With positive bandwidths h_n = O(n^{-1/5}), n h_n → ∞, and, if T = ∞, γ < 1, (T_n+1)γ^{T_n+1} = o(h_n^3) and T_n ≥ (3/5 + ε) log n / log γ^{-1} for all large n, the pair √(n h_n)(τ̂^Y_n - τ^Y - (1/2) h_n^2 ξ_1 (μ''_{Y,1}(c) - μ''_{Y,0}(c)), τ̂^A_n - τ^A - (1/2) h_n^2 ξ_1 (μ''_{A,1}(c) - μ''_{A,0}(c))) converges in distribution to the centered bivariate Gaussian with covariance [[V_YY, V_YA], [V_YA, V_AA]] of Theorem 5.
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
--   - correction: (B.13): tau^R := -(∂/∂c) V^R(π_c) = E[∑_t γ^t (Q^R_{c,t}(S_t,c,1) - Q^R_{c,t}(S_t,c,0)) f_t(c|S_t)] / E[∑_t γ^t f_t(c|S_t)] → tau^R := Δmu_R(c), the printed ratio (tauR = dmu R c); reason: by Theorem 3, -(∂/∂c) V^R(π_c) is the numerator alone, so the first equality is off by the factor F(c) = E[∑_t γ^t f_t(c|S_t)]; Lemma C.3 and the proof of Theorem 5 (p. 33, tau^R = Δmu_R(c)) use the ratio; excluded cases: none
--   - encoding: Δmu''_R(c) → iteratedDeriv 2 (mu_{R,1}) c - iteratedDeriv 2 (mu_{R,0}) c; reason: equal to (Δmu_R)''(c) when both functions are twice differentiable at c, which Assumption 6 provides
--   - encoding: tauhat^R(h) = e_1^T argmin (11) and tau^R_n = e_1^T argmin (B.12) (the argmin need not be unique); tauhat_RD = tauhat^Y/tauhat^A → the tau-coordinate of the least-norm minimizer (selParam of minNormArgmin); the ratio uses Lean's x/0 = 0; reason: a definite selection; all minimizers share tau once the profiled matrix of Lemma C.2 is invertible, which holds for all large n (population) and with probability tending to one (sample); tauhat^A = 0 has vanishing probability
--   - encoding: n IID trajectories from P_{π_c}; →p and →d as n → ∞ → the sample space (ℕ → Obs)^n with the product law sampleLaw M c n; X_n →p x as μ_n{|X_n - x| >= ε} → 0 for every ε > 0 (outer measure on non-measurable events); →d as weak convergence of laws (Mathlib TendstoInDistribution, which includes a.e.-measurability of each statistic); N(0, v) is gaussianReal 0 v (Dirac at 0 if v = 0); reason: the laws of the statistics depend only on the law of the sample, so the canonical product space loses nothing
--   - encoding: N((0,0)^T, [[V_YY, V_YA], [V_YA, V_AA]]) → multivariateGaussian 0 !![V_YY, V_YA; V_YA, V_AA] on EuclideanSpace ℝ (Fin 2), the pair as a vector; reason: Mathlib's bivariate Gaussian; the covariance matrix is positive semidefinite under the assumptions
--   - correction: Assumption 6 (envelopes B_{Q'',t}, B_{f'',t} with ∑_t γ^t E[B_{Q'',t} B_{f'',t}] < ∞) → in addition the joint envelope (J) for the second derivative of g_t = Q^R_{c,t} f_t (JointSecondDerivEnvelope); reason: this is a correction of the printed statement. The proof of Lemma C.5 (p. 49) asserts that g_t has a second derivative bounded by an integrable envelope, but ∂²g_t/∂z² contains Q ∂²f_t/∂z², and Assumption 6 does not make E[|Q| |∂²f_t/∂z²|] finite. Counterexample to the printed statement (machine-checked): T = 1, a Pareto(5/2) outcome Y_0, Y_1 = |Y_0|^{9/8} 1{Y_0 > 0}, and a density of Z_1 with a smooth perturbation of size about |Y_0|^{-1/8}, of the sign of Y_0, at distance 1/|Y_0| from the cutoff; Assumptions 3-6 hold, but z ↦ E[Y_1 f_1(z | S_1)] has a term in (z - c)_+^{3/2}, and τ^Y_n - τ^Y is of exact order h_n^{3/2}, not h_n^2; excluded cases: models in which no such integrable envelope exists
--   - correction: Assumption 5 (ii)-(iii) (m^Y_{2,t} continuous at c and locally bounded) → in addition local uniform integrability (U) of the conditional second moments near the cutoff (LocalTailUI); reason: this is a correction of the printed statement, found while repairing it; its counterexample is hand-checked, not machine-checked. The Lindeberg step of the proof of Lemma C.7 (pp. 60-61) uses that the conditional tail second moment at z = c ± h_n u tends to zero, which needs uniform integrability near c and does not follow from Assumption 5. Counterexample without (U): T = 0, c = 0, Z uniform on [-1, 1], and given Z = z ≠ 0, Y = ±z^{-2} with probability z^4/2 each and Y = 0 otherwise (Y = ±1 at z = 0); then m^Y_2 ≡ 1, Q^Y ≡ 0 and Assumptions 3-6 and (J) hold, but for h_n = n^{-1/5} the number of nonzero outcomes within the bandwidth is asymptotically Poisson(1/5), so τ̂^Y = 0 with probability about e^{-1/5}, and the limit has an atom at 0; (U) holds when Y is bounded or when a conditional moment of order 2 + δ of Γ^Y_t is bounded near c
--
--   **Formalization Note.** This statement supersedes `DynThreshRD.joint_asymptotic_normality`, which was disproved by a heavy-tailed two-period model. It adds the joint envelope condition (J) and the local uniform integrability condition (U). The new conditions are in `Def_DynThreshRD_Conditions_v2` (`Thm5Conditions_v2`); everything else is unchanged. The statement is open.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma C.7, p. 55

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD

/-- Lemma C.7, Ghosh and Wager, arXiv:2512.15244v2, pp. 55-56 (corrected: `n h_n → ∞`, and
`(T_n+1)γ^{T_n+1} = o(h_n^3)` when `T = ∞`): under Assumptions 1-6 with `h_n = O(n^{-1/5})`,
`√(n h_n)(τ̂^Y_n - τ^Y - (1/2) h_n^2 ξ_1 Δμ''_Y(c), τ̂^A_n - τ^A - (1/2) h_n^2 ξ_1 Δμ''_A(c))`
converges in distribution to `N(0, [[V_YY, V_YA], [V_YA, V_AA]])`.

**Second correction (`Thm5Conditions_v2`).** Added: the joint envelope
`JointSecondDerivEnvelope` — for some `η > 0`, `z ↦ Q^R_{c,t}(s, z, a) f_t(z | s)` has a second
derivative on `[c - η, c + η]` bounded by a measurable `B_{g'',t}(s)` with
`∑_t γ^t E[B_{g'',t}(S_t)] < ∞`. This is the envelope the proof of Lemma C.5 (p. 49) asserts;
Assumption 6 bounds `Q''` and `f''` separately and does not control `E[|Q| |f''|]`. Without it a
heavy-tailed two-period model satisfies every assumption while `τ^Y_n - τ^Y` is of order
`h_n^{3/2}`. Also added: `LocalTailUI` — for some `η > 0`, every `t`, a.e. history and both actions,
`sup_{|z-c| ≤ η} E[(Γ^Y_t)^2 1{|Γ^Y_t| > b} | S_t, Z_t = z, A_t = a] → 0` as `b → ∞`, which the
Lindeberg step of Lemma C.7 (pp. 60-61) uses. Without it: `T = 0`, `Z` uniform on `[-1, 1]`,
`c = 0`, `Y = ±z^{-2}` with probability `z^4/2` each given `Z = z` (else `0`) has `m_2 ≡ 1` and
satisfies the other assumptions, but for `h_n = n^{-1/5}` the estimator is exactly `0` with
probability about `e^{-1/5}`.
Supersedes `DynThreshRD.joint_asymptotic_normality`. -/
theorem joint_asymptotic_normality_v2 (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    ConvInDistNormal2 (sampleLaw M c)
      (fun n D => Real.sqrt ((n : ℝ) * h n) * (tauHat γ c K (h n) (Tn n) .Y D -
        tauR M T γ c f .Y - 1 / 2 * h n ^ 2 * xi1 K * dmu2 M T γ c f .Y))
      (fun n D => Real.sqrt ((n : ℝ) * h n) * (tauHat γ c K (h n) (Tn n) .A D -
        tauR M T γ c f .A - 1 / 2 * h n ^ 2 * xi1 K * dmu2 M T γ c f .A))
      !![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A] := by sorry

end DynThreshRD
