-- Prove2me | Theorems.hex_a2.hex_6c.Thm_RamanujanLostNotebook_PartI_entry_9_2_2
-- name    : RamanujanLostNotebook.PartI.entry_9_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:15:10.028744+00:00
-- url     : https://prove2.me/theorems/a26c754b-b9ae-4640-bd79-e0a719192ece
-- title:
--   Quadratic transformation of the distinct-part series
-- statement:
--   For complex q with |q|<1 and arbitrary complex a,b, satisfying b is nonzero and all (bq;q)_n are nonzero, all series below converge absolutely and the used infinite products converge, and $\phi(a)=\sum_{n\ge0}\frac{(((((\frac{((-a)\,q)}{b};q)_{n}\,{a}^{n})\,{b}^{n})\,{q}^{\frac{(n\,((3\,n)+1))}{2}})\,(1+(a\,{q}^{((2\,n)+1)})))}{((b\,q);q)_{n}}$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Define $\phi(x)=\sum_{n\ge0}x^n q^{n(n+1)/2}/(bq;q)_n$ and $g(x)=\sum_{n\ge0}x^{3n}q^{n(3n+1)/2}(1-x^2q^{2n+1})$ as needed. Differs from the printed source: we explicitly require |q|<1 and b is nonzero and all (bq;q)_n are nonzero; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Proof-only source defect: the substitution in the book’s proof on p.225 prints beta=-bq; beta=+bq gives the displayed Entry formula. The identity itself is unchanged. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 6.791759e-72 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds. Proof-only source defect: on printed p.225 / PDF p.231, the proof of (9.2.4) prints beta=-bq; beta=+bq is required. An independent pre-compile audit confirms this distinction: at q=0.25, a=0.45, b=0.6, the wrong-sign proof specialization has residual 0.0357513916011, whereas the displayed Entry has residual zero at the audit working precision. The Entry formula is unchanged.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1 and b is nonzero and all (bq;q)_n are nonzero; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 6.791759e-72 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds. Proof-only source defect: on printed p.225 / PDF p.231, the proof of (9.2.4) prints beta=-bq; beta=+bq is required. An independent pre-compile audit confirms this distinction: at q=0.25, a=0.45, b=0.6, the wrong-sign proof specialization has residual 0.0357513916011, whereas the displayed Entry has residual zero at the audit working precision. The Entry formula is unchanged.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.2, p. 225, eq. (9.2.4).

import Mathlib
import Definitions.hex_19.hex_2f.Def_RamanujanLostNotebook_PartI_ch09_ch09Phi
import Definitions.hex_a6.hex_e0.Def_RamanujanLostNotebook_PartI_ch09_ch09PhiTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_2_2 (q : ℂ) (a b : ℂ) (hq : ‖q‖ < 1) (hb : b ≠ 0)
    (hden : ∀ n : ℕ, qPoch (b * q) q n ≠ 0) :
    Summable (ch09PhiTerm q b a) ∧
    Summable (fun n : ℕ => ((((((qPoch (((-a) * q) / b) q n) * (a ^ n)) * (b ^ n)) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (a * (q ^ ((2 * n) + 1))))) / (qPoch (b * q) q n))) ∧
    (ch09Phi q b a) = (∑' n : ℕ, ((((((qPoch (((-a) * q) / b) q n) * (a ^ n)) * (b ^ n)) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (a * (q ^ ((2 * n) + 1))))) / (qPoch (b * q) q n))) := by sorry
end RamanujanLostNotebook.PartI
