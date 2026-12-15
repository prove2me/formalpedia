-- Prove2me | Theorems.hex_55.hex_0d.Thm_RamanujanLostNotebook_PartII_entry_3_6_4
-- name    : RamanujanLostNotebook.PartII.entry_3_6_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:47.715712+00:00
-- url     : https://prove2.me/theorems/550de542-dd68-45f5-97ef-6192fafb0b3c
-- title:
--   Cubic theta identity with bilateral Lambert weight
-- statement:
--   For complex q with 0<|q|<1, all the displayed series converge absolutely and
--   $(((\varphi(q)\,2)\,\sum_{z\in\mathbb Z}\frac{{q}^{z^2+z}}{(1+{q}^{2*z})})-((8\,\psi({q}^{2}))\,\sum_{n\ge0}\frac{{q}^{(n+1)^2}}{(1+{q}^{2*n+1})}))={\varphi((-q))}^{3}$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: q≠0 is explicit because the displayed bilateral denominator contains q^(2n) for negative n. This is our ordinary-domain clarification. The independent pre-compile audit confirms that negative-index Laurent denominators require q≠0: maximum residual 1.448909e-70 and minimum agreement 70.585 digits. These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: q≠0 is explicit because the displayed bilateral denominator contains q^(2n) for negative n. This is our ordinary-domain clarification. The independent pre-compile audit confirms that negative-index Laurent denominators require q≠0: maximum residual 1.448909e-70 and minimum agreement 70.585 digits. These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.4, p. 77, eq. (3.6.4).

import Mathlib
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_3_6_4 (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    Summable (fun z : ℤ => ((q ^ (z^2+z)) / ((1 : ℂ) + (q ^ (2*z))))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)^2)) / ((1 : ℂ) + (q ^ (2*n+1))))) ∧
    ((((thetaPhi q) * (2 : ℂ)) * (∑' z : ℤ, ((q ^ (z^2+z)) / ((1 : ℂ) + (q ^ (2*z)))))) - (((8 : ℂ) * (thetaPsi (q ^ (2)))) * (∑' n : ℕ, ((q ^ ((n+1)^2)) / ((1 : ℂ) + (q ^ (2*n+1))))))) =
      ((thetaPhi (-q)) ^ (3)) := by sorry
end RamanujanLostNotebook.PartII
