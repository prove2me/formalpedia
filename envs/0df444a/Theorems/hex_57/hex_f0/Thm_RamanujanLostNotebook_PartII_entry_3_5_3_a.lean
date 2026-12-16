-- Prove2me | Theorems.hex_57.hex_f0.Thm_RamanujanLostNotebook_PartII_entry_3_5_3_a
-- name    : RamanujanLostNotebook.PartII.entry_3_5_3_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:31:20.961222+00:00
-- url     : https://prove2.me/theorems/57f0cb0a-d061-4ee9-b4b0-aab3f4fbe95d
-- title:
--   Paired unilateral quintuple identity a
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $\sum_{n\ge0}\frac{({-1}^{n}\,{q}^{(5*n^2+7*n+2)/2})}{((-{q}^{3});{q}^{5})_{n+1}}=((\frac{\sum_{n\ge0}({q}^{n*(15*n+7)/2}\,(1-{q}^{8*n+4}))}{2}+\frac{\sum_{n\ge0}({q}^{(15*n^2+13*n+2)/2}\,(1-{q}^{2*n+1}))}{2})+(-1\,\frac{f((-{q}^{2}),(-{q}^{8}))}{(2\,((-q);q)_{\infty})}))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: the Location Guide (p.393/PDF 399) lists this entry without a part count, while p.69 has two independent identities (3.5.5) and (3.5.6). We record both components; the mathematical identity is unchanged. The independent pre-compile audit confirms two body components and the missing part count in the Location Guide; it reports maximum residual 7.244543e-71 and minimum agreement 69.947 digits for (3.5.5), and maximum residual 8.150111e-71 and minimum agreement 69.931 digits for (3.5.6). These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the Location Guide (p.393/PDF 399) lists this entry without a part count, while p.69 has two independent identities (3.5.5) and (3.5.6). We record both components; the mathematical identity is unchanged. The independent pre-compile audit confirms two body components and the missing part count in the Location Guide; it reports maximum residual 7.244543e-71 and minimum agreement 69.947 digits for (3.5.5), and maximum residual 8.150111e-71 and minimum agreement 69.931 digits for (3.5.6). These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.3, p. 69, eq. (3.5.5).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_3_5_3_a (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ ((5*n^2+7*n+2)/2))) / (qPoch (-(q ^ (3))) (q ^ (5)) (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ (n*(15*n+7)/2)) * ((1 : ℂ) - (q ^ (8*n+4))))) ∧
    Summable (fun n : ℕ => ((q ^ ((15*n^2+13*n+2)/2)) * ((1 : ℂ) - (q ^ (2*n+1))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ ((5*n^2+7*n+2)/2))) / (qPoch (-(q ^ (3))) (q ^ (5)) (n+1)))) =
      ((((∑' n : ℕ, ((q ^ (n*(15*n+7)/2)) * ((1 : ℂ) - (q ^ (8*n+4))))) / (2 : ℂ)) + ((∑' n : ℕ, ((q ^ ((15*n^2+13*n+2)/2)) * ((1 : ℂ) - (q ^ (2*n+1))))) / (2 : ℂ))) + ((-1 : ℂ) * ((ramanujanTheta (-(q ^ (2))) (-(q ^ (8)))) / ((2 : ℂ) * (qPochInf (-q) q))))) := by sorry
end RamanujanLostNotebook.PartII
