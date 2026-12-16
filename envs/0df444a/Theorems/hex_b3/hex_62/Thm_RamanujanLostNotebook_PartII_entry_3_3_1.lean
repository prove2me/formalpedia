-- Prove2me | Theorems.hex_b3.hex_62.Thm_RamanujanLostNotebook_PartII_entry_3_3_1
-- name    : RamanujanLostNotebook.PartII.entry_3_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:31.298076+00:00
-- url     : https://prove2.me/theorems/b3626ce9-5d2f-4ea1-86d8-b3cdab33f0aa
-- title:
--   Split unilateral form of the bilateral summation
-- statement:
--   For complex q,a,b,c with |q|<1, a,b,c nonzero and |abq²/c|<|bq|<1, suppose (aq;q²)_(n+1) and (bq/c;q²)_(n+1) are nonzero for every n≥0, and (aq/c;q²)_∞(bq/c;q²)_∞(aq;q²)_∞(bq;q²)_∞ is nonzero, all the displayed series converge absolutely and
--   $(\sum_{n\ge0}((\frac{(\frac{(c\,q)}{b};{q}^{2})_{n}}{((a\,q);{q}^{2})_{n+1}}\,{b}^{n})\,{q}^{n})-\sum_{n\ge0}\frac{((\frac{(\frac{q}{a};{q}^{2})_{n}}{(\frac{(b\,q)}{c};{q}^{2})_{n+1}}\,{a}^{n})\,{q}^{n})}{{c}^{n+1}})=\frac{(((((1-\frac{1}{c})\,(\frac{{q}^{2}}{c};{q}^{2})_{\infty})\,(\frac{((a\,b)\,{q}^{2})}{c};{q}^{2})_{\infty})\,({q}^{2};{q}^{2})_{\infty})\,((c\,{q}^{2});{q}^{2})_{\infty})}{((((\frac{(a\,q)}{c};{q}^{2})_{\infty}\,(\frac{(b\,q)}{c};{q}^{2})_{\infty})\,((a\,q);{q}^{2})_{\infty})\,((b\,q);{q}^{2})_{\infty})}$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: Our explicit regular-locus conditions exclude zero scalar, finite-product and infinite-product denominators that the printed parameter sentence does not exclude; convergence is asserted in the conclusion. For example a=2,b=1,c=2,q=1/2 satisfies the printed annulus but (aq;q²)₁=0. These restrictions are ours. The independent pre-compile audit confirms the regular-locus correction: maximum residual 1.293603e-41 and minimum agreement 38.858 digits on its sample points. These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our explicit regular-locus conditions exclude zero scalar, finite-product and infinite-product denominators that the printed parameter sentence does not exclude; convergence is asserted in the conclusion. For example a=2,b=1,c=2,q=1/2 satisfies the printed annulus but (aq;q²)₁=0. These restrictions are ours. The independent pre-compile audit confirms the regular-locus correction: maximum residual 1.293603e-41 and minimum agreement 38.858 digits on its sample points. These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.1, p. 56, eq. (3.3.1).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_3_1 (q a b c : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hann : ‖a * b * q ^ 2 / c‖ < ‖b * q‖) (hbq : ‖b * q‖ < 1)
    (hfin : ∀ n : ℕ, qPoch (a * q) (q ^ 2) (n + 1) ≠ 0 ∧ qPoch (b * q / c) (q ^ 2) (n + 1) ≠ 0)
    (hinf : qPochInf (a * q / c) (q ^ 2) * qPochInf (b * q / c) (q ^ 2) * qPochInf (a * q) (q ^ 2) * qPochInf (b * q) (q ^ 2) ≠ 0) :
    Summable (fun n : ℕ => ((((qPoch ((c * q) / b) (q ^ (2)) (n)) / (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) ∧
    Summable (fun n : ℕ => (((((qPoch (q / a) (q ^ (2)) (n)) / (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) / (c ^ (n+1)))) ∧
    ((∑' n : ℕ, ((((qPoch ((c * q) / b) (q ^ (2)) (n)) / (qPoch (a * q) (q ^ (2)) (n+1))) * (b ^ (n))) * (q ^ (n)))) - (∑' n : ℕ, (((((qPoch (q / a) (q ^ (2)) (n)) / (qPoch ((b * q) / c) (q ^ (2)) (n+1))) * (a ^ (n))) * (q ^ (n))) / (c ^ (n+1))))) =
      (((((((1 : ℂ) - ((1 : ℂ) / c)) * (qPochInf ((q ^ (2)) / c) (q ^ (2)))) * (qPochInf (((a * b) * (q ^ (2))) / c) (q ^ (2)))) * (qPochInf (q ^ (2)) (q ^ (2)))) * (qPochInf (c * (q ^ (2))) (q ^ (2)))) / ((((qPochInf ((a * q) / c) (q ^ (2))) * (qPochInf ((b * q) / c) (q ^ (2)))) * (qPochInf (a * q) (q ^ (2)))) * (qPochInf (b * q) (q ^ (2))))) := by sorry
end RamanujanLostNotebook.PartII
