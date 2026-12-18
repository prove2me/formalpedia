-- Prove2me | Theorems.hex_6c.hex_28.Thm_NSWUGHard_theorem_1_2
-- name    : NSWUGHard.theorem_1_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:42.847566+00:00
-- url     : https://prove2.me/theorems/6c280300-3599-511e-85f5-9881a658a931
-- title:
--   Theorem 1.2 — UG-hardness of approximating max budgeted allocation within 243/227 − ε
-- statement:
--   Assuming the Unique Games Conjecture (Conjecture 2.1), for every real $\varepsilon>0$ it is NP-hard to approximate the max budgeted allocation $\max_X\sum_i\min\{v_i(X_i),b_i\}$ of instances with additive (nonnegative, rational) valuations and budgets by a factor better than $243/227-\varepsilon\approx1.07$: there are constants $c,s$ with $s>0$ and $c\ge(243/227-\varepsilon)s$ such that distinguishing $\mathrm{OPT}\ge c$ from $\mathrm{OPT}\le s$ is NP-hard.
--
--   Differences from the source:
--   - reading: "assuming the unique games conjecture" → hypothesis UGC = Conjecture 2.1 as printed on p. 8 (bi-regular graphs, YES with (1 − δ)|A| fully satisfied left nodes, NO with < δ fraction satisfiable); reason: this is the version of the conjecture the paper states and uses
--   - reading: "NP-hard to approximate the max budgeted allocation by a factor better than 243/227 − ε" → NP-hardness of the gap problem OPT ≥ c versus OPT ≤ s for constants s > 0 and c ≥ (243/227 − ε)·s; reason: the proof (p. 20) produces constant thresholds 3(1 − ε) and 227/81 + ε; an algorithm with a better ratio would decide the gap problem
--   - encoding: NP-hardness, instances with rational values → PromiseNPHard: Karp reductions from every NP language (published CookPvsNP one-tape machines) into binary encodings of instances with nonnegative rational data; reason: standard formalization of "NP-hard to distinguish"; same instances
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Theorem 1.2, p. 4 (PDF 4); restated p. 20

import Mathlib
import Definitions.hex_26.hex_4a.Def_NSWUGHard_Approx
import Definitions.hex_6c.hex_98.Def_NSWUGHard_UGC

noncomputable section
open Classical

namespace NSWUGHard

/-- **Theorem 1.2** (arXiv:2605.27098v2, p. 4). Assuming the Unique Games Conjecture
(Conjecture 2.1), for every `ε > 0` it is NP-hard to approximate the max budgeted allocation of
additive (nonnegative, rational) instances with budgets by a factor better than `243/227 − ε`:
there are constants `c ≥ (243/227 − ε)·s` and `s > 0` such that distinguishing
`OPT_{USW_b} ≥ c` from `OPT_{USW_b} ≤ s` is NP-hard. -/
theorem theorem_1_2 (hUGC : UGC) (ε : ℝ) (hε : 0 < ε) :
    BudgetHardToApprox ((243 / 227 : ℝ) - ε) := by sorry

end NSWUGHard
