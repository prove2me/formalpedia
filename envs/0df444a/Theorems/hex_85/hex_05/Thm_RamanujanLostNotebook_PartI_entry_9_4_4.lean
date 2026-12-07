-- Prove2me | Theorems.hex_85.hex_05.Thm_RamanujanLostNotebook_PartI_entry_9_4_4
-- name    : RamanujanLostNotebook.PartI.entry_9_4_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:14:49.185426+00:00
-- url     : https://prove2.me/theorems/850548b0-e17f-4242-bbf8-42d5a7a6890a
-- title:
--   Even-index product denominator
-- statement:
--   For complex q with |q|<1, all series below converge absolutely and the used infinite products converge, and $(2-\sum_{n\ge0}\frac{{q}^{(n\,((2\,n)-1))}}{((-q);q)_{(2\,n)}})=g(1)$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Define $\phi(x)=\sum_{n\ge0}x^n q^{n(n+1)/2}/(bq;q)_n$ and $g(x)=\sum_{n\ge0}x^{3n}q^{n(3n+1)/2}(1-x^2q^{2n+1})$ as needed. Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 9.487553e-72 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 9.487553e-72 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.4, p. 233, eq. (9.4.5).

import Mathlib
import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_4_4 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n * ((2 * n) - 1))) / (qPoch (-q) q (2 * n)))) ∧
    Summable (ch09GTerm q 1) ∧
    (2 - (∑' n : ℕ, ((q ^ (n * ((2 * n) - 1))) / (qPoch (-q) q (2 * n))))) = (ch09G q 1) := by sorry
end RamanujanLostNotebook.PartI
