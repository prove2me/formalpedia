-- Prove2me | Theorems.hex_57.hex_f2.Thm_RamanujanLostNotebook_PartI_entry_9_4_8
-- name    : RamanujanLostNotebook.PartI.entry_9_4_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:14:10.047164+00:00
-- url     : https://prove2.me/theorems/57f212d4-2628-4447-927b-ec5991bcbb12
-- title:
--   Odd Euler product times pentagonal false theta
-- statement:
--   For complex q with |q|<1, all series below converge absolutely and the used infinite products converge, and $(1+(2\,\sum_{n\ge0}\frac{{q}^{({(n+1)}^{2}+(2\,(n+1)))}}{(({q}^{2};{q}^{2})_{n}\,(1-{q}^{(4\,(n+1))}))}))=(((-q);{q}^{2})_\infty\,g(1))$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Define $\phi(x)=\sum_{n\ge0}x^n q^{n(n+1)/2}/(bq;q)_n$ and $g(x)=\sum_{n\ge0}x^{3n}q^{n(3n+1)/2}(1-x^2q^{2n+1})$ as needed. Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 5.433407e-71 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 5.433407e-71 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.8, p. 235, eq. (9.4.16).

import Mathlib
import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_9_4_8 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (((n + 1) ^ 2) + (2 * (n + 1)))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 - (q ^ (4 * (n + 1))))))) ∧
    Multipliable (fun k : ℕ => 1 - (-q) * (q ^ 2) ^ k) ∧
    Summable (ch09GTerm q 1) ∧
    (1 + (2 * (∑' n : ℕ, ((q ^ (((n + 1) ^ 2) + (2 * (n + 1)))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 - (q ^ (4 * (n + 1))))))))) = ((qPochInf (-q) (q ^ 2)) * (ch09G q 1)) := by sorry
end RamanujanLostNotebook.PartI
