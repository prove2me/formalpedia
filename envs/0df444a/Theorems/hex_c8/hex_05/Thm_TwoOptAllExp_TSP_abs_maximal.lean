-- Prove2me | Theorems.hex_c8.hex_05.Thm_TwoOptAllExp_TSP_abs_maximal
-- name    : TwoOptAllExp.TSP.abs_maximal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:23.363131+00:00
-- url     : https://prove2.me/theorems/c8050974-2f99-51d0-87db-2c77784e3ec2
-- title:
--   Every maximal abstract improving sequence from the zero states is a rearrangement of $P_n$
-- statement:
--   This is the state-level form of the second assertion of Corollary 14: every maximal improving sequence from the initial tour is a rearrangement of the canonical sequence $P_n$.
--
--   Let $n\ge1$ and suppose $\mu$ is a function from assignments of states to $\mathbb N$ that strictly decreases along every abstract improving step starting at a valid assignment (for the tours of $G_n$ one may take the tour weight, by Lemma 12). Let $s_0,s_1,\dots,s_\ell$ be assignments with $s_0$ the all-zero assignment, such that each change $s_j\to s_{j+1}$ is an abstract improving step and no abstract improving step starts at $s_\ell$. Then there is a list of labels $L=(l_0,\dots,l_{\ell-1})$ of length $\ell$ such that
--
--   1. each change $s_j\to s_{j+1}$ is the change named by $l_j$, and
--   2. $L$ is a rearrangement of $P_n$: deleting the changes $E_i^4$ from $L$ and from $P_n$ gives the same list, and for every $j$ the subsequences of $L$ and of $P_n$ formed by the changes $D_j^0$, $E_j^4$, $E_j^0$ coincide (each $E_j^4$ lies between its corresponding $D_j^0$ and $E_j^0$).
--
--   The measure $\mu$ only guarantees termination of the abstract dynamics.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.4, Lemma 13 and Corollary 14, pp. 21-24

import Mathlib
import Definitions.hex_0d.hex_ec.Def_TwoOptAllExp_TSP_AbsDyn

namespace TwoOptAllExp.TSP

/-- Every maximal abstract improving sequence from the all-zero assignment has
as list of labels a rearrangement of `P_n`, provided the abstract steps strictly decrease some
natural-number measure on valid assignments (termination). -/
theorem abs_maximal (n : ℕ) (hn : 1 ≤ n) (μ : (Var → ℕ) → ℕ)
    (hμ : ∀ s s', IsAssignment n s → ValidStates n s → AStep n s s' → μ s' < μ s)
    (ℓ : ℕ) (f : ℕ → Var → ℕ) (h0 : f 0 = zeroS) (hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1)))
    (hmax : ∀ s', ¬ AStep n (f ℓ) s') :
    ∃ L : List Label, L.length = ℓ ∧ (∀ j l, L[j]? = some l → LRealizes (f j) (f (j + 1)) l) ∧
      IsRearrangement (P n) L := by sorry

end TwoOptAllExp.TSP
