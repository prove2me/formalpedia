-- Prove2me | Theorems.hex_81.hex_fd.Thm_RamanujanLostNotebook_PartII_entry_3_4_7
-- name    : RamanujanLostNotebook.PartII.entry_3_4_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:32.037882+00:00
-- url     : https://prove2.me/theorems/81fd3f0d-41d1-4178-b88c-3413c24cab63
-- title:
--   Two-parameter bilateral Appell identity
-- statement:
--   For complex q,a,b with |q|<1 and ab≠0, require (−1/a;q)_(n+1), (−q/b;q)_n, 1+aq^n and 1+q^(n+1)/a to be nonzero for every n≥0, and (−q/b;q)_∞≠0, all the displayed series converge absolutely and
--   $(\sum_{n\ge0}\frac{{q}^{n^2}}{((({a}^{n+1}\,{b}^{n})\,(\frac{-1}{a};q)_{n+1})\,(\frac{(-q)}{b};q)_{n})}+\sum_{n\ge0}(((((-a)\,q);q)_{n}\,((-b);q)_{n+1})\,{q}^{n+1}))=(\frac{(((-a)\,q);q)_{\infty}}{((q;q)_{\infty}\,(\frac{(-q)}{b};q)_{\infty})}\,(\sum_{n\ge0}\frac{({b}^{n}\,{q}^{n*(n+1)/2})}{(1+(a\,{q}^{n}))}+(\frac{1}{a}\,\sum_{n\ge0}\frac{{q}^{(n+1)*(n+2)/2}}{({b}^{n+1}\,(1+\frac{{q}^{n+1}}{a}))})))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: in addition to the printed a,b≠0, we require all displayed finite-product, infinite-product, and linear denominators to be nonzero. For example a=−1 satisfies the printed condition but gives 1+a=0. These regular-locus restrictions are ours; convergence is asserted in the conclusion. The independent pre-compile audit confirms that the printed allowance a=-1 creates a pole: maximum residual 2.001435e-45 and minimum agreement 45.594 digits on the regular locus. These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: in addition to the printed a,b≠0, we require all displayed finite-product, infinite-product, and linear denominators to be nonzero. For example a=−1 satisfies the printed condition but gives 1+a=0. These regular-locus restrictions are ours; convergence is asserted in the conclusion. The independent pre-compile audit confirms that the printed allowance a=-1 creates a pole: maximum residual 2.001435e-45 and minimum agreement 45.594 digits on the regular locus. These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.7, p. 67, eq. (3.4.11).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_4_7 (q a b : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (-1 / a) q (n + 1) ≠ 0)
    (hlin : ∀ n : ℕ, 1 + a * q ^ n ≠ 0 ∧ 1 + q ^ (n + 1) / a ≠ 0)
    (hb : b ≠ 0) (hbfin : ∀ n : ℕ, qPoch (-q / b) q n ≠ 0)
    (hbinf : qPochInf (-q / b) q ≠ 0) :
    Summable (fun n : ℕ => ((q ^ (n^2)) / ((((a ^ (n+1)) * (b ^ (n))) * (qPoch ((-1 : ℂ) / a) q (n+1))) * (qPoch ((-q) / b) q (n))))) ∧
    Summable (fun n : ℕ => (((qPoch ((-a) * q) q (n)) * (qPoch (-b) q (n+1))) * (q ^ (n+1)))) ∧
    Summable (fun n : ℕ => (((b ^ (n)) * (q ^ (n*(n+1)/2))) / ((1 : ℂ) + (a * (q ^ (n)))))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)*(n+2)/2)) / ((b ^ (n+1)) * ((1 : ℂ) + ((q ^ (n+1)) / a))))) ∧
    ((∑' n : ℕ, ((q ^ (n^2)) / ((((a ^ (n+1)) * (b ^ (n))) * (qPoch ((-1 : ℂ) / a) q (n+1))) * (qPoch ((-q) / b) q (n))))) + (∑' n : ℕ, (((qPoch ((-a) * q) q (n)) * (qPoch (-b) q (n+1))) * (q ^ (n+1))))) =
      (((qPochInf ((-a) * q) q) / ((qPochInf q q) * (qPochInf ((-q) / b) q))) * ((∑' n : ℕ, (((b ^ (n)) * (q ^ (n*(n+1)/2))) / ((1 : ℂ) + (a * (q ^ (n)))))) + (((1 : ℂ) / a) * (∑' n : ℕ, ((q ^ ((n+1)*(n+2)/2)) / ((b ^ (n+1)) * ((1 : ℂ) + ((q ^ (n+1)) / a)))))))) := by sorry
end RamanujanLostNotebook.PartII
