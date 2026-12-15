-- Prove2me | Theorems.hex_92.hex_f3.Thm_RamanujanLostNotebook_PartII_entry_3_4_5
-- name    : RamanujanLostNotebook.PartII.entry_3_4_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:36.269484+00:00
-- url     : https://prove2.me/theorems/92f34262-7fca-4e4a-85c3-64194c9a9076
-- title:
--   Linear-exponent Bailey companion
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $\sum_{n\ge0}(\frac{((-q);{q}^{2})_{n}}{(q;q)_{2*n+1}}\,{q}^{n})=\frac{\psi((-{q}^{3}))}{\varphi((-q))}$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.5, p. 65, eq. (3.4.8).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_3_4_5 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch (-q) (q ^ (2)) (n)) / (qPoch q q (2*n+1))) * (q ^ (n)))) ∧
    (∑' n : ℕ, (((qPoch (-q) (q ^ (2)) (n)) / (qPoch q q (2*n+1))) * (q ^ (n)))) =
      ((thetaPsi (-(q ^ (3)))) / (thetaPhi (-q))) := by sorry
end RamanujanLostNotebook.PartII
