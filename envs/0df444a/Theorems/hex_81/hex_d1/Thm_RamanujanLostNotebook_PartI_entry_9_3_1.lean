-- Prove2me | Theorems.hex_81.hex_d1.Thm_RamanujanLostNotebook_PartI_entry_9_3_1
-- name    : RamanujanLostNotebook.PartI.entry_9_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:13:51.045389+00:00
-- url     : https://prove2.me/theorems/81d12fd2-17d9-45ea-8376-3e16fe7dbfc6
-- title:
--   False triangular series from a product ratio
-- statement:
--   For complex q with |q|<1 and arbitrary complex a, satisfying |aq|<1, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{((((-a)\,q);{q}^{2})_{n}\,{((-a)\,q)}^{n})}{(((-a)\,{q}^{2});{q}^{2})_{n}}=\sum_{n\ge0}({(-a)}^{n}\,{q}^{\frac{(n\,(n+1))}{2}})$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1 and |aq|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. At q=1/2, a=-8 both series have ordinary values and all denominators are nonzero, yet the left side is 13 and the right side exceeds 26, so the unrestricted printed identity fails there. An additional boundary counterexample has q=1/2, a=-2, hence |aq|=1. The numerator (1;1/4)_n vanishes for n>=1 and the denominator (1/2;1/4)_n has only positive factors. The left sum is exactly 1; the right sum is `2.641632560655153866293842770225429434226061537956739747804651622380145`, with absolute difference `1.641632560655153866293842770225429434226061537956739747804651622380145`. Its first three terms already sum to 5/2. Termination and denominator regularity alone therefore do not permit removal of |aq|<1.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1 and |aq|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. At q=1/2, a=-8 both series have ordinary values and all denominators are nonzero, yet the left side is 13 and the right side exceeds 26, so the unrestricted printed identity fails there. An additional boundary counterexample has q=1/2, a=-2, hence |aq|=1. The numerator (1;1/4)_n vanishes for n>=1 and the denominator (1/2;1/4)_n has only positive factors. The left sum is exactly 1; the right sum is `2.641632560655153866293842770225429434226061537956739747804651622380145`, with absolute difference `1.641632560655153866293842770225429434226061537956739747804651622380145`. Its first three terms already sum to 5/2. Termination and denominator regularity alone therefore do not permit removal of |aq|<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.1, p. 227, eq. (9.3.1).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_3_1 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch ((-a) * q) (q ^ 2) n) * (((-a) * q) ^ n)) / (qPoch ((-a) * (q ^ 2)) (q ^ 2) n))) ∧
    Summable (fun n : ℕ => (((-a) ^ n) * (q ^ ((n * (n + 1)) / 2)))) ∧
    (∑' n : ℕ, (((qPoch ((-a) * q) (q ^ 2) n) * (((-a) * q) ^ n)) / (qPoch ((-a) * (q ^ 2)) (q ^ 2) n))) = (∑' n : ℕ, (((-a) ^ n) * (q ^ ((n * (n + 1)) / 2)))) := by sorry
end RamanujanLostNotebook.PartI
