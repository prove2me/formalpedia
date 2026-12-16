-- Prove2me | Theorems.hex_bd.hex_cc.Thm_RamanujanLostNotebook_PartII_entry_5_3_6_plus
-- name    : RamanujanLostNotebook.PartII.entry_5_3_6_plus
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:50:50.957952+00:00
-- url     : https://prove2.me/theorems/bdccd0af-41fb-4ab1-a213-3f89deef3e19
-- title:
--   Positive sign in the paired theta identities
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1, ∑_{n≥0}(−q;q²)_n q^(n²)/(q⁴;q⁴)_n converges absolutely to f(q,q²)/E(q⁴).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.6, p. 104.

import Mathlib
import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_6_plus (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n / qPoch (q ^ 4) (q ^ 4) n * q ^ (n ^ 2))
      (ramanujanTheta q (q ^ 2) / eulerF (q ^ 4)) := by sorry
end RamanujanLostNotebook.PartII
