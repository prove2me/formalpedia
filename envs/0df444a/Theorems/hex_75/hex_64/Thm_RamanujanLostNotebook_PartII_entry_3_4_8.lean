-- Prove2me | Theorems.hex_75.hex_64.Thm_RamanujanLostNotebook_PartII_entry_3_4_8
-- name    : RamanujanLostNotebook.PartII.entry_3_4_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:37.39198+00:00
-- url     : https://prove2.me/theorems/7564c0b8-046b-4a86-a11b-4c8b274fc469
-- title:
--   One-parameter bilateral Appell identity
-- statement:
--   For complex q,a with |q|<1 and a≠0, require 1+a≠0, (−q/a;q)_n≠0, 1+aq^n≠0 and 1+q^(n+1)/a≠0 for every n≥0, all the displayed series converge absolutely and
--   $(\sum_{n\ge0}(((-1;q)_{n+1}\,(((-a)\,q);q)_{n})\,{q}^{n+1})+(\frac{1}{(1+a)}\,\sum_{n\ge0}\frac{{q}^{n^2}}{(({a}^{n}\,((-q);q)_{n})\,(\frac{(-q)}{a};q)_{n})}))=(\frac{(((-a)\,q);q)_{\infty}}{({q}^{2};{q}^{2})_{\infty}}\,(\sum_{n\ge0}\frac{{q}^{n*(n+1)/2}}{(1+(a\,{q}^{n}))}+(\frac{1}{a}\,\sum_{n\ge0}\frac{{q}^{(n+1)*(n+2)/2}}{(1+\frac{{q}^{n+1}}{a})})))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: in addition to the printed a≠0, we require 1+a≠0, (−q/a;q)_n≠0, 1+aq^n≠0, and 1+q^(n+1)/a≠0 for every n≥0. The source allows a=−1, where 1+a=0. These regular-locus restrictions are ours; convergence is asserted in the conclusion. The independent pre-compile audit confirms that a=-1 makes the scalar denominator zero: maximum residual 1.819754e-45 and minimum agreement 45.413 digits on the regular locus. These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: in addition to the printed a≠0, we require 1+a≠0, (−q/a;q)_n≠0, 1+aq^n≠0, and 1+q^(n+1)/a≠0 for every n≥0. The source allows a=−1, where 1+a=0. These regular-locus restrictions are ours; convergence is asserted in the conclusion. The independent pre-compile audit confirms that a=-1 makes the scalar denominator zero: maximum residual 1.819754e-45 and minimum agreement 45.413 digits on the regular locus. These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.8, p. 68.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_4_8 (q a : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (has : 1 + a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-q / a) q n ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q ^ n ≠ 0 ∧ 1 + q ^ (n + 1) / a ≠ 0) :
    Summable (fun n : ℕ => (((qPoch (-1 : ℂ) q (n+1)) * (qPoch ((-a) * q) q (n))) * (q ^ (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ (n^2)) / (((a ^ (n)) * (qPoch (-q) q (n))) * (qPoch ((-q) / a) q (n))))) ∧
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / ((1 : ℂ) + (a * (q ^ (n)))))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)*(n+2)/2)) / ((1 : ℂ) + ((q ^ (n+1)) / a)))) ∧
    ((∑' n : ℕ, (((qPoch (-1 : ℂ) q (n+1)) * (qPoch ((-a) * q) q (n))) * (q ^ (n+1)))) + (((1 : ℂ) / ((1 : ℂ) + a)) * (∑' n : ℕ, ((q ^ (n^2)) / (((a ^ (n)) * (qPoch (-q) q (n))) * (qPoch ((-q) / a) q (n))))))) =
      (((qPochInf ((-a) * q) q) / (qPochInf (q ^ (2)) (q ^ (2)))) * ((∑' n : ℕ, ((q ^ (n*(n+1)/2)) / ((1 : ℂ) + (a * (q ^ (n)))))) + (((1 : ℂ) / a) * (∑' n : ℕ, ((q ^ ((n+1)*(n+2)/2)) / ((1 : ℂ) + ((q ^ (n+1)) / a))))))) := by sorry
end RamanujanLostNotebook.PartII
