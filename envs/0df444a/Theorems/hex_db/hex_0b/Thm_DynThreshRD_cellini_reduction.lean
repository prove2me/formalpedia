-- Prove2me | Theorems.hex_db.hex_0b.Thm_DynThreshRD_cellini_reduction
-- name    : DynThreshRD.cellini_reduction
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:22.997825+00:00
-- url     : https://prove2.me/theorems/db0bfd92-9610-56e4-b4a1-6e7ce0b3ba1f
-- title:
--   Lemma D.1 — under the Cellini et al. parametric model the target is ∑ γ^t θ_t
-- statement:
--   Under the parametric model (7), Y_t = ∑_{t' ≤ t} θ_{t-t'} A_{t'} + ε_t, with an infinite horizon (T = ∞, γ < 1), summable discounted effects ∑_m γ^m |θ_m| < ∞, integrable discounted outcome sums from the cutoff, and noise whose conditional means at the cutoff are not shifted by the time-t action, the target τ_RD of (9) (with nonzero denominator) equals ∑_{t=0}^∞ γ^t θ_t.
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: 'the parametric model (7)': Y_t = ∑_{t' <= t} θ_{t-t'} A_{t'} + ε_t → ε_t := Y_t - ∑_{m=0}^{t} θ_m A_{t-m}; for every t and a.e. history, E[ε_{t+j} | S_t, Z_t = c, A_t = 1] = E[ε_{t+j} | S_t, Z_t = c, A_t = 0] for all j, E[∑_j γ^j |Y_{t+j}| | S_t, Z_t = c, A_t = a] < ∞ for a = 0, 1, and ∑_m γ^m |θ_m| < ∞; reason: the proof (pp. 61-62) drops the noise terms and swaps the sums over j and m; excluded cases: noise means shifted by the current action, non-summable θ, and outcome sums for which the Q-functions are undefined
--   - encoding: the target tau_RD defined in (9) → ratio9 with the hypothesis that its denominator ∑_t γ^t E[ΔQ^A f_t(c|S_t)] is nonzero; reason: (9) is undefined when the denominator vanishes (Assumption 4 makes it positive)
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma D.1, p. 61

import Definitions.hex_51.hex_fa.Def_DynThreshRD_Cellini

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD

/-- Lemma D.1, Ghosh and Wager, arXiv:2512.15244v2, p. 61: under the parametric model (7) of
Cellini et al. (2010) and an infinite horizon, the target (9) equals `∑_{t=0}^∞ γ^t θ_t`. -/
theorem cellini_reduction (M : Model) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (θ : ℕ → ℝ)
    (hγ : DiscountOK ⊤ γ) (hf : IsRunningDensity M ⊤ f)
    (hθ : CelliniModel M γ c θ) (hden : gradSum M ⊤ γ c f .A ≠ 0) :
    ratio9 M ⊤ γ c f = ∑' t : ℕ, γ ^ t * θ t := by sorry

end DynThreshRD
