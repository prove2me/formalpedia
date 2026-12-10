-- Prove2me | Theorems.hex_78.hex_01.Thm_RamanujanLostNotebook_PartI_entry_9_5_2
-- name    : RamanujanLostNotebook.PartI.entry_9_5_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:15:26.652251+00:00
-- url     : https://prove2.me/theorems/7801f2d9-8cad-4678-b86a-04d8054ad505
-- title:
--   Product numerator and alternating companion
-- statement:
--   For complex q with |q|<1, all series below converge absolutely and the used infinite products converge, and $\sum_{n\ge0}((q;{q}^{2})_{n}\,{q}^{n})=\sum_{n\ge0}(({(-1)}^{n}\,{q}^{(((3\,n)\,n)+(2\,n))})\,(1+{q}^{((2\,n)+1)}))$. The notation is $(x;t)_n=\prod_{k=0}^{n-1}(1-x t^k)$ and $(x;t)_\infty=\prod_{k\ge0}(1-x t^k)$. Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.811136e-71 and audit accuracy label 59+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds. Differs from the printed source: the proof below Entry 9.5.2 on printed p.238 / PDF p.244 uses (-q;q²)_(n+1) and a=1 in Entry 9.5.1; the Entry requires (q;q²)_(n+1) and a=-1. An independent pre-compile audit confirms that the printed alternating plus-sign Entry is retained: at q=0.25 the final proof-chain residual is 0.498046875, while the Entry residual is zero at the audit working precision. This is a proof-only correction.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we explicitly require |q|<1; the printed Entry does not list these analytic regularity conditions. Absolute convergence is stated in the conclusion, rather than assumed. These domain choices are ours. Independent pre-compile audit confirmation: the current analytic statement has maximum residual 1.811136e-71 and audit accuracy label 59+ at q=0.25, q=-0.65, q=0.36+0.48i, and the q=0 and a=0 edges. The audit used 70 decimal digits and 320/640 terms or factors. These are numerical checks, not proofs or certified tail bounds. Differs from the printed source: the proof below Entry 9.5.2 on printed p.238 / PDF p.244 uses (-q;q²)_(n+1) and a=1 in Entry 9.5.1; the Entry requires (q;q²)_(n+1) and a=-1. An independent pre-compile audit confirms that the printed alternating plus-sign Entry is retained: at q=0.25 the final proof-chain residual is 0.498046875, while the Entry residual is zero at the audit working precision. This is a proof-only correction.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.2, p. 238.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_9_5_2 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((qPoch q (q ^ 2) n) * (q ^ n))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1))))) ∧
    (∑' n : ℕ, ((qPoch q (q ^ 2) n) * (q ^ n))) = (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1))))) := by sorry
end RamanujanLostNotebook.PartI
