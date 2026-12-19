-- Prove2me | Theorems.hex_6c.hex_4a.Thm_ProperEqExtensive_Def27_fixpa_total
-- name    : ProperEqExtensive.Def27.fixpa_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:16:05.817884+00:00
-- url     : https://prove2.me/theorems/6c4ac605-ebda-5c0e-b24e-2c01cd7539b2
-- title:
--   The $\mathsf{FIXP}_a$ problem is total
-- statement:
--   The canonical $\mathsf{FIXP}_a$ problem is total.
--
--   Consider the search problem of Definition 2.7. An instance is an arithmetic circuit $f$ with gates $+,-,\times,\max,\min$ and rational constants, mapping $[0,1]^n$ into $[0,1]^n$, together with a rational accuracy $\delta>0$. A solution is a rational point $x\in[0,1]^n$ with
--
--   $$
--   \|x-x^*\|_2\le\delta \qquad\text{for some fixed point } x^*=f(x^*)\in[0,1]^n.
--   $$
--
--   Strings that encode no instance accept every answer. Then every input has at least one solution.
--
--   This is the first half of the remark after Definitions 2.7 and 2.8 of the source: "Brouwer's fixed point theorem guarantees that both problems are total." Totality is what makes $\mathsf{FIXP}_a$ a class of total search problems. Membership results such as Theorem 5.7(1) reduce the proper-equilibrium problem to this problem.
--
--   **Formalization Note** The problem is `fixpaProblem` of the platform definition `ProperEqExtensive_Circuit`, and totality is `SearchProblem.Total` (every input has a nonempty solution set).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.1, p. 6 (PDF p. 8): Definition 2.7 and the following sentence 'Brouwer's fixed point theorem guarantees that both problems are total'.

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Def27

open ProperEqExtensive

theorem fixpa_total : fixpaProblem.Total := by sorry

end ProperEqExtensive.Def27
