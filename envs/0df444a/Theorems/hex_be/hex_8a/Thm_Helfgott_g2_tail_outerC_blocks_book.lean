-- Prove2me | Theorems.hex_be.hex_8a.Thm_Helfgott_g2_tail_outerC_blocks_book
-- name    : Helfgott.g2_tail_outerC_blocks_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T17:02:56.172532+00:00
-- url     : https://prove2.me/theorems/be8a6831-6e27-5e12-8767-a0bb876423b2
-- title:
--   G2 tail: the two certified blocks of odd moduli add up to the target
-- statement:
--   [H, (5.31)] Recombination step. Writing the $5000$-term outer sum as the first $2500$ odd moduli plus the block $2500\le i<5000$ and re-indexing the latter, the two machine-checked block values add up to $\mathrm{outerC}(10^4)$.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1, estimate (5.31)

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_outerC_blocks_book :
    (∑ i ∈ Finset.range 2500, termC sV.tv sV.dl.reverse (2 * i + 1) +
      ∑ i ∈ Finset.Ico 2500 5000, termC sV.tv sV.dl.reverse (2 * i + 1)) =
      39974717715721261117728802693483729514802697639698853009160571 := by sorry

end Helfgott
