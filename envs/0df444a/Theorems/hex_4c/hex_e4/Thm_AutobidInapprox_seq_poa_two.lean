-- Prove2me | Theorems.hex_4c.hex_e4.Thm_AutobidInapprox_seq_poa_two
-- name    : AutobidInapprox.seq_poa_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:36:52.887216+00:00
-- url     : https://prove2.me/theorems/4ce4522c-c96f-5bdc-9781-99fdcfbc633a
-- title:
--   Price of anarchy $2$ for second-price sequences with time-average RoS
-- statement:
--   The proof of [Proposition 2.6](p2m:theorem/a86e6a68-4e43-5a88-9d7a-4f9b092951fd) (Section A.1) uses only two ingredients:
--
--   1. a per-item argument, needing only that items are fully allocated to highest bidders who pay the second price;
--   2. the RoS constraints summed over all autobidders.
--
--   Both are available, round by round and on average, for the second-price sequences of Definition 4.1. The bound therefore carries over to the learning setting of Section 4, in the spirit of the result of Gaitonde et al. (2023) discussed on p. 6 that learning dynamics attain at least half the optimal liquid welfare.
--
--   Let $I$ be an autobidding instance with a nonempty finite set $N$ of autobidders and nonnegative values. Let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t\in[T]}$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then
--
--   $$\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)\ \le\ 2\cdot\frac1T\sum_{t=1}^T\mathrm{LWel}(\boldsymbol x^{(t)})\ +\ |N|\,\beta.$$
--
--   So the average welfare of any such sequence is at least half the optimum, up to the additive slack $|N|\beta/2$. In particular, Theorem 4.9's threshold $2e/(2e-1)<2$ lies strictly inside the range where approximation is trivial.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1: proof of Proposition 2.6 (Section A.1, p. 26) applied to Definition 4.1 (pp. 18-19); discussion of Gaitonde et al. 2023 (p. 6)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Price of anarchy 2 for second-price sequences** (the argument of Proposition 2.6,
arXiv:2602.09110v1, Section A.1, applied round by round to Definition 4.1; cf. the discussion of
Gaitonde et al. 2023 on p. 6). For a second-price sequence satisfying the `β`-approximate
time-average RoS constraints on an instance with nonnegative values and at least one autobidder,
the optimal welfare is at most twice the average welfare plus `|N| β`. -/
theorem seq_poa_two {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare ≤ 2 * I.seqWelfare T x + Fintype.card N * β := by
  sorry
end AutobidInapprox
