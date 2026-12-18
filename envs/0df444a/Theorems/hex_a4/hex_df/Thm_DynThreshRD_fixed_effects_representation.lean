-- Prove2me | Theorems.hex_a4.hex_df.Thm_DynThreshRD_fixed_effects_representation
-- name    : DynThreshRD.fixed_effects_representation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:18.244183+00:00
-- url     : https://prove2.me/theorems/a4df786e-f463-5ec7-bb77-3e9f681b9c30
-- title:
--   Lemma C.2 (corrected: kernel not identically zero on [0,1]) — fixed-effects (Frisch-Waugh-Lovell) representation of the optimizers
-- statement:
--   Under the conditions of Theorem 4, for R ∈ {Y, A}: the matrix M_n = ∑_{t=0}^{T_n} γ^t E_{π_c}[K_{h_n}(Z_t){X_t(h_n) - μ_t(h_n)}^{⊗2}] is invertible for all large n, the population problem (B.12) then has a minimizer, and every minimizer has τ-coordinate τ^R_n = e_1^T M_n^{-1} ∑_{t=0}^{T_n} γ^t E_{π_c}[K_{h_n}(Z_t){X_t(h_n) - μ_t(h_n)} Γ^R_t]; the empirical matrix (1/n) ∑_i ∑_t γ^t K_{h_n}(Z_{i,t}){X_{i,t}(h_n) - X̄_t(h_n)}^{⊗2} is invertible with probability tending to one, and whenever it is invertible (11) has a minimizer and every minimizer has τ-coordinate e_1^T (that matrix)^{-1} (1/n) ∑_i ∑_t γ^t K_{h_n}(Z_{i,t}){X_{i,t}(h_n) - X̄_t(h_n)} Γ^R_{i,t}.
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: conditional on S_t and Z_t > -∞, Z_t has a density f*_t(·|S_t), continuous at c almost surely; f_t := f*_t P(Z_t > -∞ | S_t) → f t s is a density of the restriction to ℝ of P[Z_t ∈ · | S_t = s] for every period t <= T and every history s (so f_t = f*_t P(Z_t > -∞ | s), the sub-probability density), and f t (S_t) is continuous at c for almost every history under π_c; reason: the suprema over all histories s_t in (8) and the use of f_t at histories reached under other cutoffs c' require f_t(·|s) at every history; the paper writes f_t(·|s) as a function of s throughout
--   - encoding: conditions stated for all t >= 0 → conditions stated for every period t <= T (all t when T = ∞); reason: periods after a finite horizon do not exist in the source model; in the Lean model they are an irrelevant extension
--   - correction: Assumption 5 (i): the kernel K is continuous, supported on [-1, 1], and not identically zero → K continuous, nonnegative, supported on [-1, 1], and not identically zero on [0, 1]; reason: K enters only through K(|Z - c|/h); a K vanishing on [0, 1] but not on [-1, 0) (e.g. a tent supported on [-1, -1/2]) gives all weights zero, so the regression (11) is degenerate, tauhat_RD is 0/0 and kappa_j = 0 makes xi_1, xi_2 undefined, and the result fails; the proofs use kappa_0 > 0 and kappa_0 kappa_2 - kappa_1^2 > 0 (pp. 40-41); excluded cases: K with K(|u|) = 0 for all u
--   - reading: Γ^R_t inside the population conditional moments m^R_{2,t}, the cross-moments of Assumption 6 and V_GH → the full future sum ∑_{j=0}^{T-t} γ^j R_{t+j} (retFrom), with m^R_{2,t} taken in [0, ∞] (continuity at c in the topology of [0, ∞]); reason: these population quantities are not indexed by n; the proof of Lemma C.1 (p. 38) uses Γ^R_{t,∞} with Q^R_{c,t} = E[Γ^R_{t,∞} | S_t, Z_t, A_t]; the [0, ∞]-valued moment has no junk value
--   - encoding: weights K(|Z_{i,t} - c|/h) and regressors Z_{i,t} - c → weight 0 at Z_{i,t} = -∞ (kw), regressor (Z_{i,t}).toReal - c; reason: K is supported on [-1, 1], so K(∞) = 0; the regressor is multiplied by a zero weight at Z = -∞
--   - encoding: 'the population-level optimizer (B.12) satisfies' and 'the empirical optimizer (11) satisfies' the displayed identities; μ_t(h), X̄_t(h) 'with arbitrary value' when the denominator is zero → existence of a minimizer and the identity for every minimizer; the fallback value 0; reason: the selection-free form; when a denominator vanishes all the corresponding kernel weights vanish, so the fallback value does not enter
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma C.2, p. 39

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix

namespace DynThreshRD

/-- Lemma C.2, Ghosh and Wager, arXiv:2512.15244v2, pp. 39-40: under the conditions of
Theorem 4, for `R ∈ {Y, A}`: the matrix `M_n = ∑_{t ≤ T_n} γ^t E[K_{h_n}(Z_t){X_t(h_n) -
μ_t(h_n)}^{⊗2}]` is invertible for all large `n`, and then a population optimizer exists and every one of (B.12)
has `τ`-coordinate `τ^R_n = e_1^T M_n^{-1} ∑_t γ^t E[K_{h_n}(Z_t){X_t(h_n) - μ_t(h_n)} Γ^R_t]`;
the empirical matrix `(1/n) ∑_i ∑_t γ^t K_{h_n}(Z_{i,t}){X_{i,t}(h_n) - X̄_t(h_n)}^{⊗2}` is
invertible with probability tending to one, and whenever it is invertible a minimizer of (11) exists and
every minimizer has `τ`-coordinate given by the empirical analogue. -/
theorem fixed_effects_representation (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    (∀ᶠ n in atTop, IsUnit (Mpop M γ c K (h n) (Tn n)).det ∧
      (∃ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ →
        θ.1 = ((Mpop M γ c K (h n) (Tn n))⁻¹ *ᵥ vpop M γ c K (h n) (Tn n) R) 0) ∧
    ProbTendstoOne (sampleLaw M c)
      (fun n => {D : Sample n | IsUnit (Memp γ c K (h n) (Tn n) D).det}) ∧
    ∀ (n : ℕ) (D : Sample n), IsUnit (Memp γ c K (h n) (Tn n) D).det →
      (∃ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ →
        θ.1 = ((Memp γ c K (h n) (Tn n) D)⁻¹ *ᵥ vemp γ c K (h n) (Tn n) R D) 0 := by sorry

end DynThreshRD
