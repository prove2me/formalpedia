-- Prove2me | Theorems.hex_9f.hex_7d.Thm_RamanujanLostNotebook_PartII_entry_5_3_8
-- name    : RamanujanLostNotebook.PartII.entry_5_3_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:50:55.634915+00:00
-- url     : https://prove2.me/theorems/9f7d90b2-9a35-4751-9f54-5d08b2577c03
-- title:
--   Signed cubic product and a psi quotient
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1, ∑_{n≥0}(−q³;q⁶)_n q^(n²)/(q²;q²)_(2n) converges absolutely to ψ(−q²)(−q⁶;q¹²)_∞/ψ(−q).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.8, p. 105.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_8 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (-(q ^ 3)) (q ^ 6) n / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (n ^ 2))
      (thetaPsi (-(q ^ 2)) / thetaPsi (-q) * qPochInf (-(q ^ 6)) (q ^ 12)) := by sorry
end RamanujanLostNotebook.PartII
