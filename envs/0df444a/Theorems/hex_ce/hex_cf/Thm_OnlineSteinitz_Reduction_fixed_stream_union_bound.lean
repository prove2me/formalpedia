-- Prove2me | Theorems.hex_ce.hex_cf.Thm_OnlineSteinitz_Reduction_fixed_stream_union_bound
-- name    : OnlineSteinitz.Reduction.fixed_stream_union_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:31.569014+00:00
-- url     : https://prove2.me/theorems/cecf3fa8-38e3-4b02-a297-0b412ff8505b
-- title:
--   Theorem 2.1 (i), randomized: one event for all prefixes
-- statement:
--   Let $E$ be a real normed space, $T\ge1$, and let the node tapes be independent with arbitrary laws $\mu_u$, each signer measurable in its tape. Suppose that for every internal node $u$ and every fixed stream $x_1,\dots,x_{m_u}$ in the unit ball, the two terminal bounds $\|\sum_i\varepsilon_ix_i\|\le V(m_u)$ and $|\sum_i\varepsilon_i|\le W(m_u)$ hold jointly with probability at least $1-p(m_u)$. Then for every fixed input $v_0,\dots,v_{T-1}$ in the unit ball, with probability at least
--   $$1-\sum_{u\text{ internal}}p(m_u),$$
--   estimate (2.3) holds simultaneously for all prefixes $0\le k\le T$ (and this is the stated bound even when the right side is negative).
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Theorem 2.1 (i), last sentence (p.6) and proof (p.10)

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory
open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem fixed_stream_union_bound {T : ℕ} (hT : 0 < T) {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ω] (rules : Node T → Signer E Ω)
    (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (rules u)) (V W p : ℕ → ℝ)
    (hloc : ∀ u ∈ internalNodes T, ∀ x : Fin u.2.val → E, (∀ i, ‖x i‖ ≤ 1) →
      ENNReal.ofReal (1 - p u.2.val) ≤
        (μ u) {η | terminalGood V W u.2.val (signHistory (rules u) η (List.ofFn x))})
    (v : Fin T → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ENNReal.ofReal (1 - ∑ u ∈ internalNodes T, p u.2.val) ≤
      (tapeLaw μ) {η | prefixGood V W (execute rules η (List.ofFn v))} := by sorry

end OnlineSteinitz.Reduction
