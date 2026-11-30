-- Prove2me | Theorems.hex_5f.hex_a9.Thm_JLPotAB_ab_noties
-- name    : JLPotAB.ab_noties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:08.435141+00:00
-- url     : https://prove2.me/theorems/5fa92728-fe8c-5e6c-ac3a-004a739ae842
-- title:
--   No ties among bids above the bottom level
-- statement:
--   Setting as in `JLPot_Framework`: independent (value, bid) laws $\mu_j$, $j\in\{0,\dots,n\}$, bid CDFs $B_j$, highest-bid CDF $F=\prod_j B_j$, and a level $g\ge0$ above which the regularity package `Reg μ g V` holds. For a profile $y$ write $M(y)=\max_j v_j$ and $b^*(y)=\max_j b_j$; $y[w\leftarrow p]$ replaces coordinate $w$ of $y$ by $p$. The hazard rates are $r_w(b)=B_w'(b)/B_w(b)$ (`rate`), $S(b)=\sum_w r_w(b)$ (`srate`), and $\ell(b)=b+1/S(b)$ (`ell`).
--
--   Almost surely under the product law $\prod_j\mu_j$, no two distinct bidders submit the same bid above $g$:
--   $$\Pr\big[\exists\,w\ne k:\ b_w=b_k>g\big]=0 .$$
--
--   This follows from the absence of bid atoms above $g$.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761; step of our potential-function proof of the main theorem (Dutch-auction loss accounting)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace JLPotAB
open JLPot

theorem ab_noties {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V) :
    ∀ᵐ y ∂(Measure.pi μ), ∀ w k, g < (y w).2 → (y w).2 = (y k).2 → w = k := by sorry

end JLPotAB
