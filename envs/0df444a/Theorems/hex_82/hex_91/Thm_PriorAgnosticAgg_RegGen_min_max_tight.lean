-- Prove2me | Theorems.hex_82.hex_91.Thm_PriorAgnosticAgg_RegGen_min_max_tight
-- name    : PriorAgnosticAgg.RegGen_min_max_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:35:00.149598+00:00
-- url     : https://prove2.me/theorems/82916faa-49f6-5b58-9401-bd1c04a3e90f
-- title:
--   $\min,\max$: $0.30097\le R_{\mathrm{Gen}}\le0.301$
-- statement:
--   **Worst-case regret of $\min$ and $\max$ on general structures, to five digits.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret over all binary-state information structures (Section 4.2 of the source); its minimax value is $\tfrac14$ (Corollary 4.2). Then
--   $$0.30097\ \le\ R_{\mathrm{Gen}}(\min)\ \le\ 0.301,\qquad 0.30097\ \le\ R_{\mathrm{Gen}}(\max)\ \le\ 0.301 .$$
--
--   The extreme aggregators $\min$ and $\max$ (the power means $M_{\mp\infty}$) are therefore about $20.4\%$ worse than the trivial forecast in the worst case, with the exact value pinned to an interval of width $3\times10^{-5}$. This sharpens the earlier bracket $[77/256,\,151/500]$. The worst case is a four-cell parity structure with prior weights $(0.43,\,0.246,\,0.246,\,0.078)$ and reports $\approx0.364$ and $\approx0.759$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_min_max_tight :
    (((30097 / 100000 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ≤ ((301 / 1000 : ℝ) : EReal)) ∧
    (((30097 / 100000 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ≤ ((301 / 1000 : ℝ) : EReal)) := by sorry
end PriorAgnosticAgg
