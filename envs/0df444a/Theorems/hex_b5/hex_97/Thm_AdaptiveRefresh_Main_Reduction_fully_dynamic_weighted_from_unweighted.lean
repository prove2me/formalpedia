-- Prove2me | Theorems.hex_b5.hex_97.Thm_AdaptiveRefresh_Main_Reduction_fully_dynamic_weighted_from_unweighted
-- name    : AdaptiveRefresh.Main.Reduction.fully_dynamic_weighted_from_unweighted
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-09T23:19:30.652178+00:00
-- url     : https://prove2.me/theorems/b597ad72-3b03-5d62-9cb8-9d1ca70efb4a
-- title:
--   Theorem 5.2 (Bernstein et al.) — amortized reduction to decremental expanders
-- statement:
--   Assume that explicitly maintained relative spectral sparsifiers can be maintained for fully dynamic unweighted graphs with the mission's operational guarantees. For each fixed exponent $r$, the weighted extension gives the same form of guarantees for fully dynamic graphs whose weights lie in $[N^{-r},N^r]$, where $N=\max(2,n)$. This specializes the bounded-ratio step of the source to a known polynomial interval. The preservation claim includes relative spectral accuracy, termination, charged initialization and amortized update work, output size, and the joint success probability.
-- source:
--   Bernstein et al., Fully-Dynamic Graph Sparsifiers Against an Adaptive Adversary, arXiv:2004.08432v3, Theorem 5.2, printed pp. 21–22, and the weighted step in §5.4, printed p. 28. https://arxiv.org/pdf/2004.08432v3#page=24

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
set_option autoImplicit false
open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

theorem fully_dynamic_weighted_from_unweighted :
  FullyDynamicUnweighted → FullyDynamicPolynomialWeightRange := by sorry

end AdaptiveRefresh.Main.Reduction
