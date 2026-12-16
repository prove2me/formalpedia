-- Prove2me | Theorems.hex_ab.hex_37.Thm_RamanujanLostNotebook_PartII_entry_5_3_4
-- name    : RamanujanLostNotebook.PartII.entry_5_3_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:12.652765+00:00
-- url     : https://prove2.me/theorems/ab377f77-21b9-447b-a915-24ab2168a930
-- title:
--   Cubic product correction to a theta quotient
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1, ∑_{n≥0}(q³;q⁶)_n q^(2n²)/((q;q²)_n(q²;q²)_(2n)) converges absolutely to f(−q,−q⁵)(q⁹;q¹⁸)_∞/E(q). Differs from the printed source: we follow the book’s authors’ corrected Entry 5.3.4 (p.103, (5.3.7)), rather than the manuscript formula; the discarded manuscript expression is not reproduced there. Our formula matches the corrected print. Independent pre-compile audit of the corrected printed display found residuals 0, 0, and about 8.7e−61 at q=0.2, 0.6, and 0.4+0.35i; the discarded manuscript formula is unavailable for comparison. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we follow the book’s authors’ corrected Entry 5.3.4 (p.103, (5.3.7)), rather than the manuscript formula; the discarded manuscript expression is not reproduced there. Our formula matches the corrected print. Independent pre-compile audit of the corrected printed display found residuals 0, 0, and about 8.7e−61 at q=0.2, 0.6, and 0.4+0.35i; the discarded manuscript formula is unavailable for comparison. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.4, p. 103, eq. (5.3.7).

import Mathlib
import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_4 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 2) (q ^ 2) (2 * n)) * q ^ (2 * n ^ 2))
      (ramanujanTheta (-q) (-(q ^ 5)) / eulerF q * qPochInf (q ^ 9) (q ^ 18)) := by sorry
end RamanujanLostNotebook.PartII
