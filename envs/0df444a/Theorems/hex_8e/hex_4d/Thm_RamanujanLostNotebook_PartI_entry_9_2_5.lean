-- Prove2me | Theorems.hex_8e.hex_4d.Thm_RamanujanLostNotebook_PartI_entry_9_2_5
-- name    : RamanujanLostNotebook.PartI.entry_9_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:13:37.792984+00:00
-- url     : https://prove2.me/theorems/8e4d1aa6-adef-4efd-90b1-3aa883788dbc
-- title:
--   Base-four square-exponent transformation
-- statement:
--   For complex q with |q|<1 and arbitrary complex a, satisfying |aq|<1, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{(({(-1)}^{n}\,{a}^{n})\,{q}^{n})}{((a\,q);{q}^{2})_{(n+1)}}=\sum_{n\ge0}\frac{(({(-1)}^{n}\,{a}^{(2\,n)})\,{q}^{(((2\,n)\,n)+(2\,n))})}{(({a}^{2}\,{q}^{2});{q}^{4})_{(n+1)}}$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1 and |aq|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. At q=1/2, a=3 all denominators are nonzero but the printed left series diverges, its term ratio tending to -3/2.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1 and |aq|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. At q=1/2, a=3 all denominators are nonzero but the printed left series diverges, its term ratio tending to -3/2.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.5, p. 226, eq. (9.2.7).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_2_5 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ n)) / (qPoch (a * q) (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (((2 * n) * n) + (2 * n)))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 4) (n + 1)))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ n)) / (qPoch (a * q) (q ^ 2) (n + 1)))) = (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (((2 * n) * n) + (2 * n)))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 4) (n + 1)))) := by sorry
end RamanujanLostNotebook.PartI
