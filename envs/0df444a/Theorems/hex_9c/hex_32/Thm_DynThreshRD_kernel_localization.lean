-- Prove2me | Theorems.hex_9c.hex_32.Thm_DynThreshRD_kernel_localization
-- name    : DynThreshRD.kernel_localization
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:21.695641+00:00
-- url     : https://prove2.me/theorems/9c32d562-8c63-59d1-990b-f9c500bb67a3
-- title:
--   Lemma C.1 (corrected: kernel not identically zero on [0,1]) — kernel localization with discounting
-- statement:
--   Under the conditions of Theorem 4, for every integer j ≥ 0 and R ∈ {Y, A}: E_{π_c}[∑_{t=0}^{T_n} γ^t K_{h_n}(Z_t) 1{Z_t ≥ c} U_t(h_n)^j Γ^R_t] → κ_j ∑_{t=0}^T γ^t E_{π_c}[Q^R_{c,t}(S_t, c, 1) f_t(c|S_t)]; the same with 1{Z_t < c} tends to (-1)^j κ_j ∑_t γ^t E_{π_c}[Q^R_{c,t}(S_t, c, 0) f_t(c|S_t)]; and with Γ^R_t replaced by 1 the two limits are κ_j ∑_t γ^t E[f_t(c|S_t)] and (-1)^j κ_j ∑_t γ^t E[f_t(c|S_t)].
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: conditional on S_t and Z_t > -∞, Z_t has a density f*_t(·|S_t), continuous at c almost surely; f_t := f*_t P(Z_t > -∞ | S_t) → f t s is a density of the restriction to ℝ of P[Z_t ∈ · | S_t = s] for every period t <= T and every history s (so f_t = f*_t P(Z_t > -∞ | s), the sub-probability density), and f t (S_t) is continuous at c for almost every history under π_c; reason: the suprema over all histories s_t in (8) and the use of f_t at histories reached under other cutoffs c' require f_t(·|s) at every history; the paper writes f_t(·|s) as a function of s throughout
--   - encoding: conditions stated for all t >= 0 → conditions stated for every period t <= T (all t when T = ∞); reason: periods after a finite horizon do not exist in the source model; in the Lean model they are an irrelevant extension
--   - correction: Assumption 5 (i): the kernel K is continuous, supported on [-1, 1], and not identically zero → K continuous, nonnegative, supported on [-1, 1], and not identically zero on [0, 1]; reason: K enters only through K(|Z - c|/h); a K vanishing on [0, 1] but not on [-1, 0) (e.g. a tent supported on [-1, -1/2]) gives all weights zero, so the regression (11) is degenerate, tauhat_RD is 0/0 and kappa_j = 0 makes xi_1, xi_2 undefined, and the result fails; the proofs use kappa_0 > 0 and kappa_0 kappa_2 - kappa_1^2 > 0 (pp. 40-41); excluded cases: K with K(|u|) = 0 for all u
--   - reading: Γ^R_t inside the population conditional moments m^R_{2,t}, the cross-moments of Assumption 6 and V_GH → the full future sum ∑_{j=0}^{T-t} γ^j R_{t+j} (retFrom), with m^R_{2,t} taken in [0, ∞] (continuity at c in the topology of [0, ∞]); reason: these population quantities are not indexed by n; the proof of Lemma C.1 (p. 38) uses Γ^R_{t,∞} with Q^R_{c,t} = E[Γ^R_{t,∞} | S_t, Z_t, A_t]; the [0, ∞]-valued moment has no junk value
--   - encoding: weights K(|Z_{i,t} - c|/h) and regressors Z_{i,t} - c → weight 0 at Z_{i,t} = -∞ (kw), regressor (Z_{i,t}).toReal - c; reason: K is supported on [-1, 1], so K(∞) = 0; the regressor is multiplied by a zero weight at Z = -∞
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma C.1, p. 38

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace DynThreshRD

/-- Lemma C.1, Ghosh and Wager, arXiv:2512.15244v2, p. 38: under the conditions of Theorem 4,
for every `j ≥ 0` and `R ∈ {Y, A}`,
`E[∑_{t=0}^{T_n} γ^t K_{h_n}(Z_t) 1{Z_t ≥ c} U_t(h_n)^j Γ^R_t] → κ_j ∑_{t=0}^T γ^t
E[Q^R_{c,t}(S_t, c, 1) f_t(c|S_t)]`, the left-side analogue (`1{Z_t < c}`) tends to
`(-1)^j κ_j ∑_t γ^t E[Q^R_{c,t}(S_t, c, 0) f_t(c|S_t)]`, and with `Γ^R_t` and `Q^R` replaced by
`1` the limits are `κ_j ∑_t γ^t E[f_t(c|S_t)]` and `(-1)^j κ_j ∑_t γ^t E[f_t(c|S_t)]`. -/
theorem kernel_localization (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (j : ℕ) (R : Resp) :
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        indGe c (Zt ω t) * Ut (h n) c ω t ^ j * Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 (kappa K j * dsum T γ (fun t =>
        ∫ ω, Q M T γ c R t (St ω t) (c : EReal) true * f t (St ω t) c ∂(law M c)))) ∧
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        (1 - indGe c (Zt ω t)) * Ut (h n) c ω t ^ j * Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 ((-1) ^ j * kappa K j * dsum T γ (fun t =>
        ∫ ω, Q M T γ c R t (St ω t) (c : EReal) false * f t (St ω t) c ∂(law M c)))) ∧
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        indGe c (Zt ω t) * Ut (h n) c ω t ^ j ∂(law M c)) atTop
      (𝓝 (kappa K j * dsum T γ (fun t => ∫ ω, f t (St ω t) c ∂(law M c)))) ∧
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        (1 - indGe c (Zt ω t)) * Ut (h n) c ω t ^ j ∂(law M c)) atTop
      (𝓝 ((-1) ^ j * kappa K j * dsum T γ (fun t => ∫ ω, f t (St ω t) c ∂(law M c)))) := by sorry

end DynThreshRD
