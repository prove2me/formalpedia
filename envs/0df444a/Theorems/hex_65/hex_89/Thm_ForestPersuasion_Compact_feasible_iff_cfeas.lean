-- Prove2me | Theorems.hex_65.hex_89.Thm_ForestPersuasion_Compact_feasible_iff_cfeas
-- name    : ForestPersuasion.Compact.feasible_iff_cfeas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:16:47.807154+00:00
-- url     : https://prove2.me/theorems/6589b674-36c7-5550-9391-ac8cb5261f76
-- title:
--   Integer compact LP rows are equivalent to the readable constraints
-- statement:
--   Let $I$ be a valid instance (a forest hierarchy, prior $0<\mu<1$, receiver payoffs with $v_i(1,1)\ge v_i(1,0)$ and $v_i(0,1)<v_i(0,0)$, and a nonnegative monotone $f$), and let $x$ be a real vector indexed by the variables of the compact LP (`ForestPersuasion_Compact_LP`). Then
--
--   $$x\ge 0 \text{ and } \sum_v \mathrm{coef}_{e,v}\,x_v=\mathrm{rhs}_e \text{ for all rows } e \iff (x_{\mathrm{val}},W,Y) \text{ satisfies the readable constraints } \mathrm{CFeas},$$
--
--   where $W$ and $Y$ are the corresponding coordinates of $x$.
--
--   The integer rows multiply each threshold difference by the common denominator $L=\prod_i\mathrm{den}(t_i)$, the prior rows by $\mathrm{den}(\mu)$ and the objective row by $\prod_k\mathrm{den}f(k)$, and decide adoption $\tau_g\ge t_\xi$ by comparing integers. Validity makes all these scalars positive and makes the integer threshold numerators and denominators represent $t_i=b_i/(a_i+b_i)$, so the two systems have the same solutions. This lemma connects the integer program handed to an exact LP solver with the probabilistic form used to relate it to signaling schemes.
-- source:
--   Zabarnyi, Designing Information in a Forest: Algorithmic Aspects, STOC 2027 submission #271, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/271.pdf, §5 (LP (2), pp. 11-13); integer scaling of the compact reformulation

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP

namespace ForestPersuasion.Compact
open ForestPersuasion.Symmetric

/-- For a valid instance, the integer LP constraints are equivalent to the readable ones. -/
theorem feasible_iff_cfeas (I : Instance) (x : Var I.val.n → ℝ) :
    Feasible I.val x ↔
      CFeas I.val (x vVal) (fun j ξ a c => x (vW j ξ a c)) (fun j ξ a c b => x (vY j ξ a c b)) := by
  sorry

end ForestPersuasion.Compact
