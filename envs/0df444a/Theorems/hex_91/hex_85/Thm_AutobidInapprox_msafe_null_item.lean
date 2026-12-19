-- Prove2me | Theorems.hex_91.hex_85.Thm_AutobidInapprox_msafe_null_item
-- name    : AutobidInapprox.msafe_null_item
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:25:58.921026+00:00
-- url     : https://prove2.me/theorems/91856688-1f95-5a21-be9e-78d085a905a5
-- title:
--   A worthless item forces $m_{\mathrm{safe},i}=0$
-- statement:
--   This theorem records a consequence of Definition 4.6 for instances that contain an item nobody values.
--
--   Let $M \ge 1$ be the multiplier cap. Suppose some item $j$ has $v_{kj} = 0$ for every autobidder $k$, and let $i$ be an autobidder with at least one competitor $i' \ne i$. Then:
--
--   1. no interval $[1,m]$ is pacing dominated for $i$;
--   2. consequently the safe multiplier of Definition 4.7 (Item 2) is
--   $$
--   m_{\mathrm{safe},i} = (1-\mu)\sup\emptyset = 0;
--   $$
--   3. no update function $\psi$ satisfies the preconditions of Lemma 4.8 for autobidder $i$, for any constant $c$.
--
--   On item $j$ every bid is $0$. With any multiplier $m'$ autobidder $i$ holds a highest bid, but with multiplier $1$ it only ties with its competitors. For some way of resolving ties it therefore does not obtain $j$, which violates pacing domination. Lemma 4.8 requires $\psi$ to take values in $[1,M]$ and to equal $m_{\mathrm{safe},i}$ below ratio $1$, which is impossible when $m_{\mathrm{safe},i}=0$. So Lemma 4.8 only applies to instances without worthless items, a harmless normalization since such items can be deleted.
--
--   **Formalization Note** The safe multiplier is the platform definition `msafe μ i` (with $\sup\emptyset = 0$); the preconditions of Lemma 4.8 are `IsSafeUpdate M (msafe μ i) c ψ`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.6 (p. 20), Definition 4.7 Item 2 and Lemma 4.8 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal

namespace AutobidInapprox

/-- **A worthless item rules out pacing domination** (arXiv:2602.09110v1, Definition 4.6, p. 20, and
Lemma 4.8, p. 21). Let `M ≥ 1`, and suppose some item `j` is valued `0` by every autobidder, and autobidder `i` has at
least one competitor. With multiplier `1`, autobidder `i` only ties at `0` on `j`, so for some way
of resolving ties it does not obtain `j`. Hence no interval `[1, m]` is pacing dominated for `i`,
its safe multiplier is `m_{safe,i} = 0`, and no update function satisfies the preconditions of
Lemma 4.8 for `i` (they require values in `[1, M]` equal to `m_{safe,i}` below ratio `1`). -/
theorem msafe_null_item {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (j : S)
    (hM : 1 ≤ I.M) (hj : ∀ i, I.val i j = 0) (i i' : N) (hii' : i' ≠ i) (μ c : ℝ) :
    (∀ mi, ¬ I.PacingDominated i mi) ∧ I.msafe μ i = 0 ∧
      ∀ ψ : ℝ≥0∞ → ℝ, ¬ IsSafeUpdate I.M (I.msafe μ i) c ψ := by
  sorry

end AutobidInapprox
