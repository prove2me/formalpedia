-- Prove2me | Theorems.hex_bd.hex_75.Thm_DynThreshRD_policy_gradient_identification
-- name    : DynThreshRD.policy_gradient_identification
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:37.772715+00:00
-- url     : https://prove2.me/theorems/bd75991e-c941-5487-8307-9c40cc37074a
-- title:
--   Theorem 3 — policy-gradient identification of the dynamic marginal policy effect
-- statement:
--   Let a dynamic thresholding model with horizon T ∈ ℕ ∪ {∞} and discount 0 < γ ≤ 1 (γ < 1 if T = ∞) satisfy Assumptions 3 and 4 at the cutoff c (Assumptions 1-2 are built into the model) and the integrability conditions (8): for some η > 0, the conditional expectations E_{π_{c'}}[∑_{j=0}^{T-t} γ^j |Y_{t+j}| | S_t = s] are bounded uniformly over periods t, histories s and cutoffs |c' - c| ≤ η, and max{|Q^Y_{c,t}(s,z,1) - Q^Y_{c,t}(s,z,0)|, 1} f_t(z|s) is bounded uniformly over t, s and |z - c| ≤ η. Then c' ↦ V^Y(π_{c'}) and c' ↦ V^A(π_{c'}) are differentiable at c with -(∂/∂c) V^R(π_c) = ∑_{t=0}^T γ^t E_{π_c}[(Q^R_{c,t}(S_t,c,1) - Q^R_{c,t}(S_t,c,0)) f_t(c|S_t)] for R = Y, A, and the marginal policy effect (6) equals the ratio (9).
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: conditional on S_t and Z_t > -∞, Z_t has a density f*_t(·|S_t), continuous at c almost surely; f_t := f*_t P(Z_t > -∞ | S_t) → f t s is a density of the restriction to ℝ of P[Z_t ∈ · | S_t = s] for every period t <= T and every history s (so f_t = f*_t P(Z_t > -∞ | s), the sub-probability density), and f t (S_t) is continuous at c for almost every history under π_c; reason: the suprema over all histories s_t in (8) and the use of f_t at histories reached under other cutoffs c' require f_t(·|s) at every history; the paper writes f_t(·|s) as a function of s throughout
--   - encoding: conditions stated for all t >= 0 → conditions stated for every period t <= T (all t when T = ∞); reason: periods after a finite horizon do not exist in the source model; in the Lean model they are an irrelevant extension
--   - encoding: the suprema in (8) are finite → one real bound B for both suprema, the first stated in [0, ∞] (lintegral of ∑_j γ^j |Y_{t+j}|) so no integrability is presupposed; reason: equivalent formulation without junk values
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Theorem 3, p. 7

import Definitions.hex_a1.hex_86.Def_DynThreshRD_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD

/-- Theorem 3, Ghosh and Wager, arXiv:2512.15244v2, p. 7: under Assumptions 1-4 and the
integrability conditions (8), `c' ↦ V^Y(π_{c'})` and `c' ↦ V^A(π_{c'})` are differentiable at
`c` with `-(∂/∂c) V^R(π_c) = ∑_{t=0}^T γ^t E_{π_c}[(Q^R_{c,t}(S_t,c,1) - Q^R_{c,t}(S_t,c,0))
f_t(c|S_t)]` (`R = Y, A`), and the marginal policy effect (6) equals the ratio (9); for finite
`T`, and for `T = ∞` with `γ < 1`. -/
theorem policy_gradient_identification (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (hγ : DiscountOK T γ) (hA3 : Assumption3 M T γ c f) (hA4 : Assumption4 M T γ c f)
    (h8 : IntegrabilityCond8 M T γ c f) :
    HasDerivAt (value M T γ .Y) (-gradSum M T γ c f .Y) c ∧
    HasDerivAt (value M T γ .A) (-gradSum M T γ c f .A) c ∧
    tauRD6 M T γ c = ratio9 M T γ c f := by sorry

end DynThreshRD
