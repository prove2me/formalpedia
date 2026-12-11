-- Prove2me | Theorems.hex_da.hex_35.Thm_RamanujanLostNotebook_PartI_entry_9_2_6
-- name    : RamanujanLostNotebook.PartI.entry_9_2_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:13:46.071986+00:00
-- url     : https://prove2.me/theorems/da3518ea-f570-4238-927f-c602fb9738e7
-- title:
--   Product times a triangular series
-- statement:
--   For complex q with |q|<1 and arbitrary complex a, satisfying 1+a q^k is nonzero for every k≥0, all series below converge absolutely and the used infinite products converge, and $(((a\,q)\,(((-a)\,q);{q}^{2})_\infty)\,\sum_{n\ge0}\frac{(({(-1)}^{n}\,{a}^{n})\,{q}^{\frac{(n\,(n+1))}{2}})}{((-a);q)_{(n+1)}})=\sum_{n\ge0}\frac{({a}^{(n+1)}\,{q}^{{(n+1)}^{2}})}{(({q}^{2};{q}^{2})_{n}\,(1+(a\,{q}^{(2\,n)})))}$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1 and 1+a q^k is nonzero for every k≥0; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 3.848664e-71 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1 and 1+a q^k is nonzero for every k≥0; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 3.848664e-71 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.6, p. 226.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_9_2_6 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a * q ^ k ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ ((n * (n + 1)) / 2))) / (qPoch (-a) q (n + 1)))) ∧
    Multipliable (fun k : ℕ => 1 - ((-a) * q) * (q ^ 2) ^ k) ∧
    Summable (fun n : ℕ => (((a ^ (n + 1)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 + (a * (q ^ (2 * n))))))) ∧
    (((a * q) * (qPochInf ((-a) * q) (q ^ 2))) * (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ ((n * (n + 1)) / 2))) / (qPoch (-a) q (n + 1))))) = (∑' n : ℕ, (((a ^ (n + 1)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q ^ 2) (q ^ 2) n) * (1 + (a * (q ^ (2 * n))))))) := by sorry
end RamanujanLostNotebook.PartI
