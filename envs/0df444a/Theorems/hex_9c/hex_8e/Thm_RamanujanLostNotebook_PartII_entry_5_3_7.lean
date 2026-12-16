-- Prove2me | Theorems.hex_9c.hex_8e.Thm_RamanujanLostNotebook_PartII_entry_5_3_7
-- name    : RamanujanLostNotebook.PartII.entry_5_3_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:51:16.328194+00:00
-- url     : https://prove2.me/theorems/9c8e0a6f-448c-4f13-b76a-16c8a9f176e8
-- title:
--   Cubic psi quotient
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1, ∑_{n≥0}(−q;q²)_n q^(n²+2n)/(q⁴;q⁴)_n converges absolutely to ψ(q³)/E(q⁴).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.7, p. 105.

import Mathlib
import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_7 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2 + 2 * n))
      (thetaPsi (q ^ 3) / eulerF (q ^ 4)) := by sorry
end RamanujanLostNotebook.PartII
