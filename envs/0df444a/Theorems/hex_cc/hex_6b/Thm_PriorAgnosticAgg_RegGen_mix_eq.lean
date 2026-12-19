-- Prove2me | Theorems.hex_cc.hex_6b.Thm_PriorAgnosticAgg_RegGen_mix_eq
-- name    : PriorAgnosticAgg.RegGen_mix_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:19:01.597828+00:00
-- url     : https://prove2.me/theorems/cc6bad7f-06b3-52c6-b76b-c0690ca440e9
-- title:
--   Mixtures of general-minimax aggregators are general-minimax
-- statement:
--   **The general-minimax aggregators form a convex set.** Let $R_{\mathrm{Gen}}$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2); its minimax value is $\tfrac14$ (Corollary 4.2). If $f$ and $g$ are Borel measurable aggregation functions with $R_{\mathrm{Gen}}(f)=R_{\mathrm{Gen}}(g)=\tfrac14$, then for every $t\in[0,1]$
--   $$R_{\mathrm{Gen}}\bigl(t f+(1-t)g\bigr)=\tfrac14 .$$
--
--   For example, taking $g\equiv\tfrac12$ shows that shrinking any general-minimax aggregator toward $\tfrac12$ by a constant factor keeps it general-minimax. The factor must be constant: a measurable selection that switches between $f$ and $\tfrac12$ depending on the reports can fail. Numerically, the switch "use $\tfrac12$ when both reports are below $\tfrac12$, the arithmetic mean otherwise" has general regret about $0.299$.
-- source:
--   arXiv:2604.24517v2, Lemma 2.1 (p. 7), Section 4.2 and Corollary 4.2 (p. 18-19)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u
open Set

namespace PriorAgnosticAgg
theorem RegGen_mix_eq (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hF : RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) (hG : RegGen.{u} g = ((1 / 4 : ℝ) : EReal)) :
    RegGen.{u} (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
