-- Prove2me | Theorems.hex_9e.hex_06.Thm_RamanujanLostNotebook_PartI_corollary_5_2_2
-- name    : RamanujanLostNotebook.PartI.corollary_5_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:02:39.959729+00:00
-- url     : https://prove2.me/theorems/9e06046c-7060-4136-ad31-5c9d8ffd1fdc
-- title:
--   Cancellation of separated root-of-unity sums
-- statement:
--   For a primitive mth root q and 1≤r≤floor(m/2), the sum of q^(sum of the indices) over Cₘ(r)=Aₘ₋₁(r)∪Bₘ(r) is zero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Corollary 5.2.2, p. 129, eq. (5.2.1).

import Mathlib
import Definitions.hex_c0.hex_86.Def_RamanujanLostNotebook_PartI_ch05_ch05C
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem corollary_5_2_2 (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m / 2)
    (q : ℂ) (hq : IsPrimitiveRoot q m) :
    (∑ s ∈ ch05C m r, q ^ (∑ j ∈ s, j)) = 0 := by sorry
end RamanujanLostNotebook.PartI
