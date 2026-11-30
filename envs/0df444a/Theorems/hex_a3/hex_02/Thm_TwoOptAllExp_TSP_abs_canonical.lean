-- Prove2me | Theorems.hex_a3.hex_02.Thm_TwoOptAllExp_TSP_abs_canonical
-- name    : TwoOptAllExp.TSP.abs_canonical
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:35.880503+00:00
-- url     : https://prove2.me/theorems/a3020594-3cf8-5000-9f72-eb0c25126d92
-- title:
--   The canonical sequence $P_n$ is a maximal abstract improving sequence from the zero states
-- statement:
--   This is the state-level form of the first assertion of Lemma 13 and Corollary 14: the canonical sequence $P_n$ is an improving sequence from the initial tour, and it ends at a local optimum.
--
--   Let $n\ge 1$ and let $P_n=(l_0,l_1,\dots,l_{L-1})$ be the canonical sequence of labelled changes defined by the recursions (3)–(6) (p. 21). Then there are assignments of states $s_0,s_1,\dots,s_L$ such that
--
--   1. $s_0$ is the all-zero assignment (the states of $\tau_0$);
--   2. for every $j<L$, the change from $s_j$ to $s_{j+1}$ is an abstract improving step (a valid single-state change listed in Table 5 and realized by a 2-swap) and it is the change named by the label $l_j$;
--   3. no abstract improving step starts at $s_L$.
--
--   **Formalization Note** The sequence is given as a function $f:\mathbb N\to(\text{states}\to\mathbb N)$; only $f(0),\dots,f(L)$ matter.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.4, Lemma 13 and Corollary 14, pp. 21-24

import Mathlib
import Definitions.hex_0d.hex_ec.Def_TwoOptAllExp_TSP_AbsDyn

namespace TwoOptAllExp.TSP

/-- The canonical sequence `P_n` is an abstract improving sequence from the
all-zero assignment, realizing the labels of `P_n`, and it ends in a state without improving
change. -/
theorem abs_canonical (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℕ → Var → ℕ, f 0 = zeroS ∧
      (∀ j < (P n).length, AStep n (f j) (f (j + 1)) ∧
        ∀ l, (P n)[j]? = some l → LRealizes (f j) (f (j + 1)) l) ∧
      ∀ s', ¬ AStep n (f (P n).length) s' := by sorry

end TwoOptAllExp.TSP
