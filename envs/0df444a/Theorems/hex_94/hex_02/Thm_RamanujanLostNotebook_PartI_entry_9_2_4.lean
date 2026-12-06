-- Prove2me | Theorems.hex_94.hex_02.Thm_RamanujanLostNotebook_PartI_entry_9_2_4
-- name    : RamanujanLostNotebook.PartI.entry_9_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:13:36.231354+00:00
-- url     : https://prove2.me/theorems/94023ac5-245b-4833-9b26-c815dc3e66df
-- title:
--   Alternating square-exponent transformation
-- statement:
--   For complex q with |q|<1 and arbitrary complex a, satisfying |aq|<1, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{(({(-1)}^{n}\,{a}^{(2\,n)})\,{q}^{(n\,n)})}{(({a}^{2}\,{q}^{2});{q}^{2})_{n}}=(1-(a\,\sum_{n\ge0}\frac{({a}^{(n+1)}\,{q}^{(n+1)})}{(((-a)\,q);q)_{(n+1)}}))$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1 and |aq|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Proof-only source defect: the substitution on p.225 cites (9.2.1), which defines phi; it uses the Rogers–Fine identity (9.1.1). The identity itself is unchanged. At q=1/2, a=3 all denominators are nonzero but the right series diverges by its term ratio tending to 3/2.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1 and |aq|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. At q=1/2, a=3 all denominators are nonzero but the right series diverges by its term ratio tending to 3/2.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.4, p. 225, eq. (9.2.6).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_2_4 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * n))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 2) n))) ∧
    Summable (fun n : ℕ => (((a ^ (n + 1)) * (q ^ (n + 1))) / (qPoch ((-a) * q) q (n + 1)))) ∧
    (∑' n : ℕ, (((((-1 : ℂ) ^ n) * (a ^ (2 * n))) * (q ^ (n * n))) / (qPoch ((a ^ 2) * (q ^ 2)) (q ^ 2) n))) = (1 - (a * (∑' n : ℕ, (((a ^ (n + 1)) * (q ^ (n + 1))) / (qPoch ((-a) * q) q (n + 1)))))) := by sorry
end RamanujanLostNotebook.PartI
