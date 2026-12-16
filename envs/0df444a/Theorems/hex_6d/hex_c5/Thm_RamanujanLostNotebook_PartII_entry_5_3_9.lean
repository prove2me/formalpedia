-- Prove2me | Theorems.hex_6d.hex_c5.Thm_RamanujanLostNotebook_PartII_entry_5_3_9
-- name    : RamanujanLostNotebook.PartII.entry_5_3_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:51:06.213774+00:00
-- url     : https://prove2.me/theorems/6dc53fba-6187-4c92-8120-81bba88f2715
-- title:
--   Unsigned cubic product with a squared odd Euler denominator
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1, ∑_{n≥0}(q³;q⁶)_n q^(n²)/((q;q²)_n²(q⁴;q⁴)_n) converges absolutely to ψ(q²)(q⁶;q¹²)_∞/ψ(−q). Differs from the printed source: we follow the book’s authors’ corrected Entry 5.3.9 (p.106); the discarded manuscript expression is not reproduced there. Our formula matches the corrected print, including the squared length-n factor (q;q²)_n². Independent pre-compile audit of the corrected printed display found residuals 0, about 1.9e−60, and about 1.6e−61 at q=0.2, 0.6, and 0.4+0.35i; the discarded manuscript formula is unavailable for comparison. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we follow the book’s authors’ corrected Entry 5.3.9 (p.106); the discarded manuscript expression is not reproduced there. Our formula matches the corrected print, including the squared length-n factor (q;q²)_n². Independent pre-compile audit of the corrected printed display found residuals 0, about 1.9e−60, and about 1.6e−61 at q=0.2, 0.6, and 0.4+0.35i; the discarded manuscript formula is unavailable for comparison. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.9, p. 106.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_9 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (q ^ 3) (q ^ 6) n /
        (qPoch q (q ^ 2) n ^ 2 * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      (thetaPsi (q ^ 2) / thetaPsi (-q) * qPochInf (q ^ 6) (q ^ 12)) := by sorry
end RamanujanLostNotebook.PartII
