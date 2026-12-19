-- Prove2me | Theorems.hex_a0.hex_b5.Thm_DynThreshRD_latent_state_g_formula
-- name    : DynThreshRD.latent_state_g_formula
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:23.359487+00:00
-- url     : https://prove2.me/theorems/a0b5033e-8d07-5263-8cd8-82220f6c2855
-- title:
--   Proposition 2 — a latent-state model with threshold actions satisfies the g-formula
-- statement:
--   Let a (possibly unobserved) state U_t in an arbitrary measurable space satisfy the latent-state model (4): kernels P[U_0], P[Z_t | U_t] and P[Y_t, U_{t+1} | U_t, S_t, Z_t, A_t], none depending on the cutoff, with A_t = 1{Z_t ≥ c}. Then the observed sequence (Z_t, A_t, Y_t) satisfies the g-formula with policy-independent kernels: there is one dynamic thresholding model whose trajectory law under π_c equals the law of the observed sequence under π_c, for every cutoff c (Assumption 2 under Assumption 1).
--
--   Differences from the source:
--   - generalization: the kernel P[Y_t, U_{t+1} | S_t, Z_t, A_t] of (4) → a kernel P[Y_t, U_{t+1} | U_t, S_t, Z_t, A_t] that may also depend on U_t; reason: the proof (pp. 27-28) conditions on U_t; the printed kernel is the special case not depending on U_t
--   - encoding: the latent trajectory up to U_{T+1} for a horizon T → latent kernels for every t ∈ ℕ and the Ionescu-Tulcea law on ℕ → U × Obs; for finite T the kernels after T are an arbitrary extension; reason: every finite-horizon model extends, and finite-horizon marginals are coordinate projections
--   - encoding: 'Assumption 2 holds': the joint law factors by (3) with policy-independent conditional probabilities → ∃ one Model M (the policy-independent g-formula kernels) such that, for every cutoff c, the law of the observed part of the latent trajectory under π_c is law M c; reason: the g-formula kernels are the same for every policy
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Proposition 2, p. 4

import Definitions.hex_e9.hex_ca.Def_DynThreshRD_LatentModel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD

/-- Proposition 2, Ghosh and Wager, arXiv:2512.15244v2, p. 4: if a (possibly unobserved) state
`U_t` satisfies (4), then the observed sequence `(Z_t, A_t, Y_t)` satisfies the g-formula with
policy-independent kernels (Assumption 2): one g-formula model `M` produces, for every cutoff
`c`, the law of the observed sequence under the threshold policy `π_c` (Assumption 1). -/
theorem latent_state_g_formula {U : Type*} [MeasurableSpace U] (L : LatentModel U) :
    ∃ M : Model, ∀ c : ℝ, (latentLaw L c).map obsPart = law M c := by sorry

end DynThreshRD
