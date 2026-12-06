-- Prove2me | Theorems.hex_6b.hex_c9.Thm_RamanujanLostNotebook_PartI_entry_9_5_1
-- name    : RamanujanLostNotebook.PartI.entry_9_5_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:15:53.728138+00:00
-- url     : https://prove2.me/theorems/6bc9d58c-a36f-477e-ac6d-a5b71c1f4644
-- title:
--   Parameter companion with cubic square exponents
-- statement:
--   For complex q with |q|<1 and arbitrary complex a, satisfying 1+a q^(2k+1) is nonzero for every k≥0, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{(({(-1)}^{n}\,{a}^{(2\,n)})\,{q}^{(n\,(n+1))})}{(((-a)\,q);{q}^{2})_{(n+1)}}=\sum_{n\ge0}(({a}^{(3\,n)}\,{q}^{(((3\,n)\,n)+(2\,n))})\,(1-(a\,{q}^{((2\,n)+1)})))$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1 and 1+a q^(2k+1) is nonzero for every k≥0; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 3.622272e-71 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1 and 1+a q^(2k+1) is nonzero for every k≥0; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 3.622272e-71 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.1, p. 237.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_5_1 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ (2 * k + 1) ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * (n + 1)))) / (qPoch ((-a) * q) (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => (((a ^ (3 * n)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (a * (q ^ ((2 * n) + 1)))))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * (n + 1)))) / (qPoch ((-a) * q) (q ^ 2) (n + 1)))) = (∑' n : ℕ, (((a ^ (3 * n)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (a * (q ^ ((2 * n) + 1)))))) := by sorry
end RamanujanLostNotebook.PartI
