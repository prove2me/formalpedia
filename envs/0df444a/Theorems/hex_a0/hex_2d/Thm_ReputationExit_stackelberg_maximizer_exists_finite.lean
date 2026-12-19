-- Prove2me | Theorems.hex_a0.hex_2d.Thm_ReputationExit_stackelberg_maximizer_exists_finite
-- name    : ReputationExit.stackelberg_maximizer_exists_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:20:53.718792+00:00
-- url     : https://prove2.me/theorems/a02d2ed8-05b7-5911-9988-af32ab31df75
-- title:
--   Stackelberg maximizers exist when the long-run action set is finite
-- statement:
--   This is footnote 11 of Luo, *Reputation in the Shadow of Exit* (p. 9). After defining the lower Stackelberg payoff
--   $$V_*=\sup_{c\in C}\ \min_{\alpha\in N(c)}\frac{f(\alpha,c)v(\alpha,c)}{1-f(\alpha,c)}$$
--   and letting $c^*$ be a maximizer, the source remarks: "Throughout, suppose such a maximizer exists. This is true if, for example $C$ is finite." The theorem is stated for an arbitrary discount factor $\delta$, as in Appendix B.2, and covers the upper Stackelberg payoff $V^*$, "defined analogously", as well.
--
--   Work in the reduced environment with long-run action set $C\ni0$. For $c\in C$ let
--   $$\underline w_\delta(c)=\inf_{\alpha\in N(c)}\mathrm{rv}_\delta(\alpha,c),\qquad \bar w_\delta(c)=\sup_{\alpha\in N(c)}\mathrm{rv}_\delta(\alpha,c),$$
--   where $\mathrm{rv}_\delta(\alpha,c)=\mathrm{pay}(\alpha,c)/(1-\delta f(\alpha,c))$ is the value of repeating $(\alpha,c)$ forever. Let $V_*(\delta)=\sup_c\underline w_\delta(c)$ and $V^*(\delta)=\sup_c\bar w_\delta(c)$. If $C$ is finite, then:
--
--   1. there is a lower Stackelberg action $c^*$, i.e. $\underline w_\delta(c)\le\underline w_\delta(c^*)$ for all $c\in C$, and $V_*(\delta)=\underline w_\delta(c^*)$;
--   2. there is an upper Stackelberg action $\bar c$, i.e. $\bar w_\delta(c)\le\bar w_\delta(\bar c)$ for all $c\in C$, and $V^*(\delta)=\bar w_\delta(\bar c)$.
--
--   The existence of these maximizers is used throughout the paper whenever "$c^*$, a maximizer in $V_*$" is fixed.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 2.2, definition of V_*, V^* and footnote 11, p. 9

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, p. 9, footnote 11: "Throughout, suppose such a maximizer exists. This is true if, for example C is finite." -/
theorem stackelberg_maximizer_exists_finite {R Y : Type*} (E : Env R Y) (hfin : E.C.Finite) (δ : ℝ) :
    (∃ c : E.C, E.IsLowerStackelbergAction δ c ∧ E.lowerStackelberg δ = E.lowerResp δ c) ∧
    (∃ c : E.C, E.IsUpperStackelbergAction δ c ∧ E.upperStackelberg δ = E.upperResp δ c) := by sorry

end ReputationExit
