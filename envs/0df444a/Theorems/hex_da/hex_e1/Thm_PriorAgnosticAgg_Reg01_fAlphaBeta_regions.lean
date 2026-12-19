-- Prove2me | Theorems.hex_da.hex_e1.Thm_PriorAgnosticAgg_Reg01_fAlphaBeta_regions
-- name    : PriorAgnosticAgg.Reg01_fAlphaBeta_regions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:23:06.980208+00:00
-- url     : https://prove2.me/theorems/dae1e8e9-d670-5e45-ac79-549a5ee3f973
-- title:
--   Weighted log-odds pooling in the two-expert model
-- statement:
--   **Weighted log-odds pooling in the two-expert model.** For weights $\alpha,\beta\ge0$ the weighted log-odds aggregator $f_{\alpha,\beta}$ is defined on reports $x_1,x_2\in(0,1)$ by
--   $$\operatorname{logit} f_{\alpha,\beta}(x_1,x_2)=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2 ,$$
--   with the boundary convention of Definition 3.1. With equal weights it is the paper's log-odds aggregator: $f_{\alpha,\alpha}=f_\alpha$.
--
--   Let $R_{01}(f)$ be the worst-case expected squared regret of $f$ in the two-expert model with binary state $\{0,1\}$ (Section 3); its minimax value is $\tfrac14$. Then:
--
--   1. if $\alpha,\beta\ge0$ and $\alpha+\beta\le1$, then $R_{01}(f_{\alpha,\beta})=\tfrac14$;
--   2. for $\alpha\ge0$: $R_{01}(f_{\alpha,0})=\tfrac14\iff\alpha\le2$, and likewise $R_{01}(f_{0,\alpha})=\tfrac14\iff\alpha\le2$;
--   3. for $\alpha\ge0$: $R_{01}(f_{\alpha,\alpha})=\tfrac14\iff\alpha\le1$;
--   4. if $\alpha+\beta>2$, then $R_{01}(f_{\alpha,\beta})>\tfrac14$.
--
--   So the general-structure classification of weighted log-odds pooling known so far holds verbatim in the paper's two-expert model.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8, log-odds aggregator f_alpha), Section 3 (two-expert model with binary state) and Corollary 4.2 (p. 18, minimax value 1/4)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
universe u

namespace PriorAgnosticAgg
theorem Reg01_fAlphaBeta_regions :
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      Reg.{u} (fAlphaBeta α β) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (Reg.{u} (fAlphaBeta α 0) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) ∧
      (Reg.{u} (fAlphaBeta 0 α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (Reg.{u} (fAlphaBeta α α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1)) ∧
    (∀ α β : ℝ, 2 < α + β →
      ((1 / 4 : ℝ) : EReal) < Reg.{u} (fAlphaBeta α β) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)) := by sorry
end PriorAgnosticAgg
