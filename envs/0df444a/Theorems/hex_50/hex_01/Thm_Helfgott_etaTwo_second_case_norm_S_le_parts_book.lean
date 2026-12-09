-- Prove2me | Theorems.hex_50.hex_01.Thm_Helfgott_etaTwo_second_case_norm_S_le_parts_book
-- name    : Helfgott.etaTwo_second_case_norm_S_le_parts_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T04:48:05.4062+00:00
-- url     : https://prove2.me/theorems/5001e1e1-1317-52f0-a76d-d1acec664ced
-- title:
--   [H,(3.11)] Vaughan split: $|S_{\eta_2}|\le|S_{I,\log}|+|S_{I'}|+|S_{II}|+3\log x$
-- statement:
--   ## [H, (3.11)]: Vaughan split in norm: $|S_{\eta_2}|\le|S_{I,\log}|+|S_{I'}|+|S_{II}|+3\log x$
--
--   For $\alpha\in\mathbb R/\mathbb Z$, $1\le x$, integers $U,V$ with $V\le x/4$,
--   $$\|S_{\eta_2}(\alpha;x)\|\ \le\ \|S_I(\alpha;x,U)\|_{\log}+\|S_{I'}(\alpha;x,U,V)\|+\|S_{II}(\alpha;x,U,V)\|+3\log x .$$
--
--   **Proof content.** `norm_S_le_parts` (`MinorArcs/Assembly.lean`): Vaughan's identity with $u=1,v=2$ (`decomposition`, from `TypeI.lean`/`Decomposition.lean`), the vanishing of the $S_{0,\infty}$ term for $V\le x/4$ (`S0inf_eq_zero`), and $\|S_{0,2}\|\le3\log x$ (`norm_S0two_le`, only powers of $2$ contribute for the even $n$ part). Then $\|a+b+c\|\le\|a\|+\|b\|+\|c\|$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/Assembly.lean` (`norm_S_le_parts`); [H, (3.9)–(3.11)].
-- source:
--   calr3/ternary-goldbach MinorArcs/Assembly.lean norm_S_le_parts

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_norm_S_le_parts_book (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ)
    (hx : 1 ≤ x) (hV : (V : ℝ) ≤ x / 4) :
    ‖coordinatedExpSum etaTwo x α‖ ≤
      ‖typeILog α x (U : ℝ)‖ + ‖typeI2 α x (U : ℝ) (V : ℝ)‖ + ‖typeII α x U V‖ +
        3 * Real.log x := by sorry

end Helfgott
