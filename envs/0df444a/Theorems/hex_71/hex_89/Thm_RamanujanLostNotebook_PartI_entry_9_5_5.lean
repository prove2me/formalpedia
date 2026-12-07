-- Prove2me | Theorems.hex_71.hex_89.Thm_RamanujanLostNotebook_PartI_entry_9_5_5
-- name    : RamanujanLostNotebook.PartI.entry_9_5_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:16:04.529993+00:00
-- url     : https://prove2.me/theorems/71894fb9-8786-4e04-bf16-f4ff50464c2c
-- title:
--   Complex substitution companion with corrected denominator
-- statement:
--   For complex q with |q|<1, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}\frac{{(-{q}^{2})}^{\frac{(n\,(n+1))}{2}}}{((-q);(-{q}^{2}))_{(n+1)}}=\sum_{n\ge0}(({(-1)}^{\frac{(n\,(n+1))}{2}}\,{q}^{(((3\,n)\,n)+(2\,n))})\,(1-({(-1)}^{n}\,{q}^{((2\,n)+1)})))$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Differs from the printed source: on p.239 the left denominator is (-q;-q²)_n; we use (-q;-q²)_(n+1). This is our correction, forced algebraically by the book’s stated substitution a=-i, q→iq in Entry 9.5.1. The printed left side has q coefficient 0, whereas the right side has -1. At q=0.2 the printed left side is 0.96661290666557474953 and the right side 0.79967743999344849715; the corrected sides agree within 1e-45 at the tested points (numerical evidence, not a proof). No external erratum was consulted. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.280666e-71 at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds. An independent pre-compile audit independently confirms our n+1 repair on printed p.239 / PDF p.245: the maximum residual for the literal printed n denominator is 2.094374, compared with 1.280666e-71 for our corrected expression at the five audit points. At q=0.25 the printed residual is 0.200793457217 and the corrected residual is zero at the audit working precision. The original coefficient obstruction and substitution calculation are unchanged.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Differs from the printed source: on p.239 the left denominator is (-q;-q²)_n; we use (-q;-q²)_(n+1). This is our correction, forced algebraically by the book’s stated substitution a=-i, q→iq in Entry 9.5.1. The printed left side has q coefficient 0, whereas the right side has -1. At q=0.2 the printed left side is 0.96661290666557474953 and the right side 0.79967743999344849715; the corrected sides agree within 1e-45 at the tested points (numerical evidence, not a proof). No external erratum was consulted. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.280666e-71 at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds. An independent pre-compile audit independently confirms our n+1 repair on printed p.239 / PDF p.245: the maximum residual for the literal printed n denominator is 2.094374, compared with 1.280666e-71 for our corrected expression at the five audit points. At q=0.25 the printed residual is 0.200793457217 and the corrected residual is zero at the audit working precision. The original coefficient obstruction and substitution calculation are unchanged.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.5, p. 239.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_5_5 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((-(q ^ 2)) ^ ((n * (n + 1)) / 2)) / (qPoch (-q) (-(q ^ 2)) (n + 1)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ ((n * (n + 1)) / 2)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (((-1 : ℂ) ^ n) * (q ^ ((2 * n) + 1)))))) ∧
    (∑' n : ℕ, (((-(q ^ 2)) ^ ((n * (n + 1)) / 2)) / (qPoch (-q) (-(q ^ 2)) (n + 1)))) = (∑' n : ℕ, ((((-1 : ℂ) ^ ((n * (n + 1)) / 2)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (((-1 : ℂ) ^ n) * (q ^ ((2 * n) + 1)))))) := by sorry
end RamanujanLostNotebook.PartI
