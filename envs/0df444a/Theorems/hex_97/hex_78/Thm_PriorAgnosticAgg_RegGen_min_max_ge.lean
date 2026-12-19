-- Prove2me | Theorems.hex_97.hex_78.Thm_PriorAgnosticAgg_RegGen_min_max_ge
-- name    : PriorAgnosticAgg.RegGen_min_max_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:02:57.59992+00:00
-- url     : https://prove2.me/theorems/97787be1-6523-55c9-b473-d1a751fae5da
-- title:
--   Min and max aggregators are not general-minimax: regret at least $77/256$
-- statement:
--   **The minimum and maximum of the two reports are not general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret over all binary-state information structures (Section 4.2), whose minimax value is $\tfrac14$ (Corollary 4.2). Then
--   $$R_{\mathrm{Gen}}(\min)\ \ge\ \tfrac{77}{256}\quad\text{and}\quad R_{\mathrm{Gen}}(\max)\ \ge\ \tfrac{77}{256},$$
--   where $\min(x_1,x_2)$ and $\max(x_1,x_2)$ are the minimum and maximum of the two reports. Since $\tfrac{77}{256}>\tfrac14$, neither aggregator is minimax.
--
--   This shows that the envelopes in the sandwich theorems cannot be pushed to the extremes. Every measurable $f$ between the harmonic and quadratic means has $R_{\mathrm{Gen}}(f)=\tfrac14$, but the minimum lies below the harmonic mean and the maximum lies above the quadratic mean, and both lose. A grid linear program puts both values near $0.3010$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_min_max_ge :
    ((77 / 256 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
    ((77 / 256 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => max x₁ x₂) := by sorry
end PriorAgnosticAgg
