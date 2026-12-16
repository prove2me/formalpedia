-- Prove2me | Theorems.hex_c7.hex_19.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_reduction_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_dense_reduction_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T00:59:23.911447+00:00
-- url     : https://prove2.me/theorems/c719a01a-d022-5df3-ae76-453ef7251f4a
-- title:
--   The exact sparse branch extends the dense scheduler to all unweighted inputs
-- statement:
--   A dense scheduler meeting its resource and success bounds yields the full unweighted sparsification guarantee once linked with the exact sparse branch. The statement also gives the equivalent quadratic energy inequalities for a valid input graph.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_b4.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseReduction

set_option autoImplicit false
open SpectralSparsify.Sampling

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_dense_reduction_specifications :
    (DenseUnweightedScheduler → FullyDynamicUnweighted) ∧
    (∀ {n : ℕ} {ε : ℝ} {G H : Graph}, ValidGraph n G →
      (SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
        (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
        weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x)) := by sorry

end AdaptiveRefresh.Main.Reduction
