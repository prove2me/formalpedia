-- Prove2me | Theorems.hex_68.hex_b1.Thm_RamanujanLostNotebook_PartI_entry_9_3_5
-- name    : RamanujanLostNotebook.PartI.entry_9_3_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:13:52.400702+00:00
-- url     : https://prove2.me/theorems/68b13971-966a-407a-9d0a-018424f266c0
-- title:
--   Parameter series with moving product argument
-- statement:
--   For complex q with |q|<1 and arbitrary complex a, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{((((-a)\,{q}^{(n+1)});q)_{n}\,{q}^{n})}{(q;q)_{n}}=\frac{\sum_{n\ge0}({a}^{n}\,{q}^{\frac{((3\,n)\,(n+1))}{2}})}{(q;q)_\infty}$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.053149e-70 and audit accuracy label 60+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.053149e-70 and audit accuracy label 60+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.5, p. 230, eq. (9.3.11).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_9_3_5 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n))) ∧
    Summable (fun n : ℕ => ((a ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) ∧
    Multipliable (fun k : ℕ => 1 - q * q ^ k) ∧
    (∑' n : ℕ, (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n))) = ((∑' n : ℕ, ((a ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) / (qPochInf q q)) := by sorry
end RamanujanLostNotebook.PartI
