-- Prove2me | Theorems.hex_a8.hex_e9.Thm_RamanujanLostNotebook_PartI_entry_9_4_9
-- name    : RamanujanLostNotebook.PartI.entry_9_4_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:14:18.379978+00:00
-- url     : https://prove2.me/theorems/a8e9ef06-1b8d-4985-a4b0-f4fdf7c85f7d
-- title:
--   Alternating pentagonal companion
-- statement:
--   For complex q with |q|<1, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{((q;{q}^{2})_{n}\,{q}^{n})}{((-q);q)_{(2\,n)}}=\sum_{n\ge0}(({(-1)}^{n}\,{q}^{\frac{(n\,((3\,n)+1))}{2}})\,(1+{q}^{((2\,n)+1)}))$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 3.625809e-72 and audit accuracy label 59+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 3.625809e-72 and audit accuracy label 59+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.9, p. 236, eq. (9.4.18).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_4_9 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q (2 * n)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (q ^ ((2 * n) + 1))))) ∧
    (∑' n : ℕ, (((qPoch q (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q (2 * n)))) = (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (q ^ ((2 * n) + 1))))) := by sorry
end RamanujanLostNotebook.PartI
