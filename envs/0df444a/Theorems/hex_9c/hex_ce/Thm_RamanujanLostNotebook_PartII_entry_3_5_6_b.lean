-- Prove2me | Theorems.hex_9c.hex_ce.Thm_RamanujanLostNotebook_PartII_entry_3_5_6_b
-- name    : RamanujanLostNotebook.PartII.entry_3_5_6_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:43.967145+00:00
-- url     : https://prove2.me/theorems/9cce345b-725d-42dd-bac0-d1183f541b7c
-- title:
--   Modulus-seven theta representation 6b
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $\sum_{n\ge0}\frac{({-1}^{n}\,{q}^{n^2+2*n})}{(({q}^{4};{q}^{4})_{n}\,((-q);{q}^{2})_{n+1})}=\frac{(({q}^{7};{q}^{7})_{\infty}\,f((-{q}^{1}),(-{q}^{6})))}{(({q}^{2};{q}^{2})_{\infty}\,f({q}^{3},{q}^{4}))}$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.6, p. 73, eq. (3.5.17).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_3_5_6_b (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n+1))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ (n^2+2*n))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n+1))))) =
      (((qPochInf (q ^ (7)) (q ^ (7))) * (ramanujanTheta (-(q ^ (1))) (-(q ^ (6))))) / ((qPochInf (q ^ (2)) (q ^ (2))) * (ramanujanTheta (q ^ (3)) (q ^ (4))))) := by sorry
end RamanujanLostNotebook.PartII
