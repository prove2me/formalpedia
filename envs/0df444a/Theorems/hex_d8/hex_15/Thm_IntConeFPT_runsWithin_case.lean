-- Prove2me | Theorems.hex_d8.hex_15.Thm_IntConeFPT_runsWithin_case
-- name    : IntConeFPT.runsWithin_case
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-12-01T12:20:18.232436+00:00
-- url     : https://prove2.me/theorems/d815a65a-9944-5b83-8cde-afdc884d5ec5
-- title:
--   Machine case distinction on a leading symbol 3
-- statement:
--   For any two machines $A$ and $B$ of the IntConeFPT machine model there are a constant $c$ and a machine $W$ such that for all words $x,y$ and bounds $T\ge 0$: if $x$ does not start with the symbol $3$ and $A$ maps $x$ to $y$ within time $T$, then $W$ maps $x$ to $y$ within $c(T+1)(|x|+|y|+2)^c$; and if $B$ maps $x$ to $y$ within time $T$, then $W$ maps $3x$ to $y$ within $c(T+1)(|x|+|y|+2)^c$.
-- source:
--   Standard composition of machines (case distinction on the first input symbol), auxiliary to Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), proof of Lemma 13

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine

open OnlineCRS.Combine

namespace IntConeFPT

theorem runsWithin_case (A B : Machine) :
    ∃ (c : ℕ) (W : Machine), ∀ (x y : List Sym) (T : ℝ), 0 ≤ T →
      (x.head? ≠ some 3 → RunsWithin A x y T →
        RunsWithin W x y (c * (T + 1) * ((x.length : ℝ) + y.length + 2) ^ c)) ∧
      (RunsWithin B x y T →
        RunsWithin W (3 :: x) y (c * (T + 1) * ((x.length : ℝ) + y.length + 2) ^ c)) := by sorry

end IntConeFPT
