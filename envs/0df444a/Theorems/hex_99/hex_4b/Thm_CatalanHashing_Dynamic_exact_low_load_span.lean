-- Prove2me | Theorems.hex_99.hex_4b.Thm_CatalanHashing_Dynamic_exact_low_load_span
-- name    : CatalanHashing.Dynamic.exact_low_load_span
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T16:27:57.905675+00:00
-- url     : https://prove2.me/theorems/994ba925-509e-52bc-8373-95d14caa76da
-- title:
--   Expected physical span with validated backup reads
-- statement:
--   Fix $\delta,D>0$. Use the three-lane dictionary with initial size-class allocations totaling at most $1/8$ and inverse allocation at size $s$ at most $D\max(1,\log_2 s)^{1+\delta}$. Let $L_i$ be one plus the greatest relative address requested during full evaluation of operation $i$, or zero if no address is needed, with a full scan charged on failure. For each ordinary window $I$ of an oblivious valid trace satisfying the low-load volume bound, the algorithm obeys
--   $$\mathbb E\!\left[\sum_{i\in I}(L_i+1)\right]\leq A_{\delta,D}\sum_{i\in I} b_i,$$
--   where $b_i$ is the Theorem 1.4 operation budget with unit load multiplier. The constant is uniform over table parameters, the trace, and the chosen erasure code. Both the primary path and a successful backup path reach the exact-key check and the operation's update continuation.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, §§5–6 and Appendix C. https://arxiv.org/html/2611.05235v1#A3

import Definitions.hex_f5.hex_d7.Def_CatalanHashing_Dynamic_ExactLookupMachine
open MeasureTheory
open scoped NNReal ENNReal Classical

namespace CatalanHashing.Dynamic
open BufferAction LowLoadTrace

/-- Expected relative-address span of the concrete low-load machine, amortized within one window. -/
theorem exact_low_load_span :
    ∀ δ : ℝ, 0<δ → ∀ D : ℝ, 0<D → ∃ A : ℝ≥0,
      ∀ (N K T w : ℕ), 0<T → 64*T ≤ 2^K → 2^K ≤ N → N^64 ≤ 2^w →
      ∀ base : ℕ → ℕ, DepthBudget δ D base → ∀ code : Codebook w, GoodCode code →
      ∀ ε : ℝ, 0<ε → ε<1/2 → ∀ σ : List (Op w), Valid N ε σ →
      ∀ e : ℕ, let I := windowIndices T σ e
        64*(∑ i ∈ I, σ[i].rebuildWords) ≤ 2^K →
        (∫⁻ ω, ∑ i ∈ I, ((ExactLookup.spanExact (G:=2^K) code N K T base σ i ω + 1 : ℕ) : ℝ≥0∞)
          ∂(omegaMeasure w)) ≤ (A : ℝ≥0∞)*∑ i ∈ I, ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
