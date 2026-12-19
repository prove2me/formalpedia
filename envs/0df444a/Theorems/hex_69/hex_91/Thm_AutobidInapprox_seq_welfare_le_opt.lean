-- Prove2me | Theorems.hex_69.hex_91.Thm_AutobidInapprox_seq_welfare_le_opt
-- name    : AutobidInapprox.seq_welfare_le_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:48.498037+00:00
-- url     : https://prove2.me/theorems/699137b2-ca1d-5d6b-82d2-4a429ebe0e06
-- title:
--   The welfare of a sequence is at most the optimal welfare
-- statement:
--   This lemma relates the welfare of a sequence in Section 4 to the optimal welfare, the benchmark against which approximation factors are measured.
--
--   Consider an autobidding instance, and recall that the optimal welfare is
--   $$\mathrm{OPT}=\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)=\sup_{\boldsymbol x^*}\sum_i\sum_j x^*_{ij}v_{ij},$$
--   the supremum over all allocations $\boldsymbol x^*$ with entries in $[0,1]$ that fully allocate every item. Let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t=1}^T$, $T\ge 1$, satisfy Items 1-3 of Definition 4.1: multipliers in $[1,M]$, allocations in $[0,1]$, only top bidders win, and every item fully allocated. Then
--   $$\frac1T\sum_{t=1}^T\mathrm{LWel}(\boldsymbol x^{(t)})\ \le\ \mathrm{OPT}.$$
--
--   The ratio between the optimal welfare and the welfare of any second-price sequence, in particular any responsive learning sequence, is therefore always at least $1$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.1 (pp. 18-19: welfare of a sequence = average welfare across the T rounds) and Section 2 (p. 7: optimal liquid welfare sup over allocations)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The welfare of a sequence is at most the optimal welfare** (arXiv:2602.09110v1, Section 4,
pp. 18-19 with Section 2, p. 7). In every round of a sequence satisfying Items 1-3 of Definition 4.1
the allocation `x^{(t)}` is an allocation (entries in `[0, 1]`, every item fully allocated), so its
welfare is at most `sup_{x*} LWel(x*)`; hence so is the average welfare over `T ≥ 1` rounds. -/
theorem seq_welfare_le_opt {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (hT : 1 ≤ T) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsAuctionSeq T m x) :
    I.seqWelfare T x ≤ I.optAllocWelfare := by
  sorry

end AutobidInapprox
