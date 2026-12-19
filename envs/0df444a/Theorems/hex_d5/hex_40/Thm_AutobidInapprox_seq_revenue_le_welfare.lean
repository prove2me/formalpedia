-- Prove2me | Theorems.hex_d5.hex_40.Thm_AutobidInapprox_seq_revenue_le_welfare
-- name    : AutobidInapprox.seq_revenue_le_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:33.889193+00:00
-- url     : https://prove2.me/theorems/d540e5b0-2b1a-5b9f-9090-47bb9394c062
-- title:
--   Sequence revenue is at most welfare plus $|N|\beta$
-- statement:
--   This is a direct consequence of Item 4 of Definition 4.1 (pp. 18-19): summing the time-average RoS constraints of all autobidders bounds the revenue of a sequence by its welfare plus the total slack.
--
--   Consider an autobidding instance with a finite set $N$ of autobidders, and a sequence $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t=1}^T$ that is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints. That is, for every autobidder $i$,
--   $$\frac1T\sum_{t=1}^T\sum_j x^{(t)}_{ij}v_{ij}\ \ge\ \frac1T\sum_{t=1}^T\sum_j x^{(t)}_{ij}p^{(t)}_{ij}-\beta ,$$
--   where $p^{(t)}_{ij}$ is the highest competing bid. Then
--   $$\frac1T\sum_{t=1}^T\mathrm{Revenue}(\boldsymbol m^{(t)})\ \le\ \frac1T\sum_{t=1}^T\mathrm{Wel}(\boldsymbol x^{(t)})+|N|\,\beta .$$
--
--   The bound shows that the slack $\beta$ of Definition 4.1 lets the total revenue exceed the welfare by up to $|N|\beta$. This is why the reductions of Section 4 rescale the label assignment gadget by $\eta$ and tie $\beta$ to the instance, for example $\beta=\eta M$ in the proof of Theorem 4.5.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.1 (pp. 18-19), Item 4 summed over all autobidders

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue is at most welfare plus the total RoS slack** (arXiv:2602.09110v1, Definition 4.1,
pp. 18-19). Summing the `β`-approximate time-average RoS constraints (Item 4) over all autobidders:
for every second-price sequence satisfying the `β`-approximate time-average RoS constraints, the
average revenue is at most the average welfare plus `|N| β`. -/
theorem seq_revenue_le_welfare {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsSecondPriceSeq T β m x) :
    I.seqRevenue T m x ≤ I.seqWelfare T x + Fintype.card N * β := by
  sorry

end AutobidInapprox
