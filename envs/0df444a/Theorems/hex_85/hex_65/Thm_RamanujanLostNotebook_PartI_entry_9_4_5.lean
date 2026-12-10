-- Prove2me | Theorems.hex_85.hex_65.Thm_RamanujanLostNotebook_PartI_entry_9_4_5
-- name    : RamanujanLostNotebook.PartI.entry_9_4_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:14:22.556991+00:00
-- url     : https://prove2.me/theorems/85655dde-0717-46f0-8a0b-03e63c3e86e0
-- title:
--   Odd part of the parameter pentagonal series
-- statement:
--   For complex q with |q|<1 and arbitrary complex a, satisfying 1+a² q^(4k+3) is nonzero for every k≥0, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{(({(-1)}^{n}\,{a}^{((4\,n)+3)})\,{q}^{(2\,{(n+1)}^{2})})}{(((-{a}^{2})\,{q}^{3});{q}^{4})_{(n+1)}}=\frac{(g(a)-g((-a)))}{2}$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Define $\phi(x)=\sum_{n\ge0}x^n q^{n(n+1)/2}/(bq;q)_n$ and $g(x)=\sum_{n\ge0}x^{3n}q^{n(3n+1)/2}(1-x^2q^{2n+1})$ as needed. Differs from the printed source: we explicitly require |q|<1 and 1+a² q^(4k+3) is nonzero for every k≥0; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 9.055679e-72 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1 and 1+a² q^(4k+3) is nonzero for every k≥0; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 9.055679e-72 and audit accuracy label 70w at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.5, p. 234, eq. (9.4.7).

import Mathlib
import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_4_5 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1)
    (hden : ∀ k : ℕ, 1 + a ^ 2 * q ^ (4 * k + 3) ≠ 0) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ ((4 * n) + 3))) * (q ^ (2 * ((n + 1) ^ 2)))) / (qPoch ((-(a ^ 2)) * (q ^ 3)) (q ^ 4) (n + 1)))) ∧
    Summable (ch09GTerm q a) ∧
    Summable (ch09GTerm q (-a)) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ ((4 * n) + 3))) * (q ^ (2 * ((n + 1) ^ 2)))) / (qPoch ((-(a ^ 2)) * (q ^ 3)) (q ^ 4) (n + 1)))) = (((ch09G q a) - (ch09G q (-a))) / 2) := by sorry
end RamanujanLostNotebook.PartI
