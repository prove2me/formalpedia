-- Prove2me | Theorems.hex_63.hex_93.Thm_PriorAgnosticAgg_RegGen_fPre_eq
-- name    : PriorAgnosticAgg.RegGen_fPre_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:16:36.555199+00:00
-- url     : https://prove2.me/theorems/63937754-af45-5964-adc2-eb4b86e1aa29
-- title:
--   $f_{\mathrm{pre}}$ on general structures: $R_{\mathrm{Gen}}(f_{\mathrm{pre}})=1/4$
-- statement:
--   **The precision-weighted average is minimax-optimal on general information structures.** Let $f_{\mathrm{pre}}$ be the precision-weighted average of Section 4.1. With precision $\varphi(x)=\frac1{x(1-x)}$, it equals $\frac{\varphi(x_1)x_1+\varphi(x_2)x_2}{\varphi(x_1)+\varphi(x_2)}$ if $|x_1-x_2|\le0.4$ and $\frac{\sqrt{\varphi(x_1)}x_1+\sqrt{\varphi(x_2)}x_2}{\sqrt{\varphi(x_1)}+\sqrt{\varphi(x_2)}}$ otherwise, with the boundary rules of Arieli et al. (2018). Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast. The supremum is over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, priors and information structures, with no independence or ordering assumption. Then
--   $$R_{\mathrm{Gen}}(f_{\mathrm{pre}})=\frac14 .$$
--
--   Corollary 4.1 shows that $f_{\mathrm{pre}}$ is minimax-optimal on Blackwell-ordered structures, with value $\frac{5\sqrt5-11}8$. By Corollary 4.2 the general minimax value is $\tfrac14$, there attained by the constant $\tfrac12$. This theorem shows that $f_{\mathrm{pre}}$ attains the minimax value on general structures as well, so it loses nothing on the most pessimistic class. On conditionally independent structures, by contrast, its regret is at least $0.02946$.
--
--   **Formalization Note** `RegGen f` is the platform's worst-case regret over all instances, valued in `EReal`; `fPre` is the platform definition, including the boundary rules.
-- source:
--   arXiv:2604.24517v2, Section 4.1 p. 17 (precision-weighted average f_pre of Arieli et al. 2018) and Corollary 4.2 (general information structures: inf_f Reg = 1/4); Lemma 2.1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
universe u

namespace PriorAgnosticAgg
theorem RegGen_fPre_eq : RegGen.{u} fPre = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
