-- Prove2me | Theorems.hex_8d.hex_cb.Thm_RamanujanLostNotebook_PartII_entry_3_4_6
-- name    : RamanujanLostNotebook.PartII.entry_3_4_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:34.682072+00:00
-- url     : https://prove2.me/theorems/8dcb1e8c-3fbc-49bf-8ec6-47f077df7cb3
-- title:
--   Bilateral Gaussian series with positive Pochhammer factors
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $(\sum_{n\ge0}\frac{{q}^{2*n^2+3*n+1}}{(q;{q}^{2})_{n+1}}+\sum_{n\ge0}(({-1}^{n}\,(q;{q}^{2})_{n})\,{q}^{n^2+n}))=({({q}^{2};{q}^{2})_{\infty}}^{2}\,\sum_{n\ge0}\frac{{q}^{n*(n+1)/2}}{{(q;q)_{n}}^{2}})$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.6, p. 66, eq. (3.4.10).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_4_6 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (2*n^2+3*n+1)) / (qPoch q (q ^ (2)) (n+1)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2+n)))) ∧
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / ((qPoch q q (n)) ^ (2)))) ∧
    ((∑' n : ℕ, ((q ^ (2*n^2+3*n+1)) / (qPoch q (q ^ (2)) (n+1)))) + (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2+n))))) =
      (((qPochInf (q ^ (2)) (q ^ (2))) ^ (2)) * (∑' n : ℕ, ((q ^ (n*(n+1)/2)) / ((qPoch q q (n)) ^ (2))))) := by sorry
end RamanujanLostNotebook.PartII
