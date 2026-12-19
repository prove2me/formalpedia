-- Prove2me | Theorems.hex_97.hex_82.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_one_half_eq
-- name    : PriorAgnosticAgg.RegGen_fAlphaBeta_one_half_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:37:43.379594+00:00
-- url     : https://prove2.me/theorems/97825993-a7e8-5d9a-97e4-dd71e27ee5fa
-- title:
--   Weighted log-odds pooling with weights $(1,\tfrac12)$ is minimax
-- statement:
--   **Weighted log-odds pooling with weights $(1,\tfrac12)$ is minimax.** For weights $\alpha,\beta\ge0$ let $f_{\alpha,\beta}$ be the weighted log-odds aggregator,
--   $$\operatorname{logit} f_{\alpha,\beta}(x_1,x_2)=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2 \qquad (x_1,x_2\in(0,1)),$$
--   with the boundary convention of Definition 3.1. Then
--   $$R_{\mathrm{Gen}}(f_{1,1/2})=R_{\mathrm{Gen}}(f_{1/2,1})=\tfrac14,\qquad R_{01}(f_{1,1/2})=R_{01}(f_{1/2,1})=\tfrac14 .$$
--   Here $R_{\mathrm{Gen}}$ is the worst-case expected squared regret over all binary-state information structures, and $R_{01}$ the worst case in the two-expert model with states $\{0,1\}$. Both have minimax value $\tfrac14$.
--
--   Weighted log-odds pooling is conjectured to be minimax exactly when $\alpha+\beta\le2$. Before this result, minimaxity was known on the triangle $\alpha+\beta\le1$, on the axes up to weight $2$, and on the diagonal $\alpha=\beta\le1$; failure was known for $\alpha+\beta>2$. The point $(1,\tfrac12)$, with total weight $\tfrac32$, is the first point off the axes and the diagonal with total weight above $1$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8, log-odds aggregator), Section 3 (two-expert model) and Corollary 4.2 (p. 18, minimax value 1/4 over general structures)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlphaBeta_one_half_eq :
    RegGen.{u} (fAlphaBeta 1 (1/2)) = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fAlphaBeta (1/2) 1) = ((1 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fAlphaBeta 1 (1/2)) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fAlphaBeta (1/2) 1) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
