-- Prove2me | Theorems.hex_8b.hex_78.Thm_PriorAgnosticAgg_RegGen_power_mean_neg_eq
-- name    : PriorAgnosticAgg.RegGen_power_mean_neg_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:27:25.142288+00:00
-- url     : https://prove2.me/theorems/8b78cad2-d513-5826-a017-e731a7f58be0
-- title:
--   Power means $M_p$, $-2\le p\le-1$, are general-minimax
-- statement:
--   **Power means $M_p$ with $-2\le p\le-1$ are general-minimax.** For reports $x_1,x_2\in(0,1]$ let
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p},$$
--   and set $M_p=0$ when a report is $0$; this is the continuous extension for $p<0$. Then $R_{\mathrm{Gen}}(M_p)=\tfrac14$ for every $p\in[-2,-1]$. Here $R_{\mathrm{Gen}}$ is the worst-case regret over all binary-state information structures (Section 4.2), and $\tfrac14$ is its minimax value (Corollary 4.2).
--
--   Together with the earlier results, $M_p$ is general-minimax for every $p\in[-2,4]$. The endpoints are sharp to second order: parity structures give $R_{\mathrm{Gen}}(M_p)>\tfrac14$ for every $p<-2$ and every $p>4$, and this is proved for $p\le-3$ and $p\ge5$.
--
--   **Formalization Note** Lean's real power gives $0^p=0$ for $p\ne0$, which would make the printed formula equal $2^{-1/p}x_2$ at $x_1=0$. The statement therefore uses the explicit value $0$ when a report is $0$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_neg_eq (p : ℝ) (hp : p ∈ Set.Icc (-2:ℝ) (-1)) :
    RegGen.{u} (fun x₁ x₂ => if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
