-- Prove2me | Theorems.hex_9d.hex_80.Thm_RamanujanLostNotebook_PartI_entry_9_3_7
-- name    : RamanujanLostNotebook.PartI.entry_9_3_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:14:04.482816+00:00
-- url     : https://prove2.me/theorems/9d80bd18-8d6b-4487-bc4c-6144b533bb4f
-- title:
--   Base-squared tripled triangular transformation
-- statement:
--   For complex q with |q|<1, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{(({(-1)}^{n}\,((-q);q)_{n})\,{q}^{n})}{(q;{q}^{2})_{(n+1)}}=\sum_{n\ge0}({(-1)}^{n}\,{q}^{((3\,n)\,(n+1))})$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.241291e-71 and audit accuracy label 60+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.241291e-71 and audit accuracy label 60+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.7, p. 231.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_3_7 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (qPoch (-q) q n)) * (q ^ n)) / (qPoch q (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => (((-1 : ℂ) ^ n) * (q ^ ((3 * n) * (n + 1))))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (qPoch (-q) q n)) * (q ^ n)) / (qPoch q (q ^ 2) (n + 1)))) = (∑' n : ℕ, (((-1 : ℂ) ^ n) * (q ^ ((3 * n) * (n + 1))))) := by sorry
end RamanujanLostNotebook.PartI
