-- Prove2me | Theorems.hex_73.hex_11.Thm_ProperEqExtensive_T57_fixpa_one_player
-- name    : ProperEqExtensive.T57.fixpa_one_player
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:29:34.176348+00:00
-- url     : https://prove2.me/theorems/73110adc-3f29-5e45-9f19-578b56471cc4
-- title:
--   Theorem 5.7(1) for one-player games: near-proper equilibrium is in FIXP$_a$
-- statement:
--   This is part (1) of Theorem 5.7 of the source, FIXP$_a$ membership, proved in full for one-player extensive-form games.
--
--   **Claim.** Consider the search problem in which the instance is a one-player extensive-form game $\Gamma$ in sequence form together with a rational $\delta>0$. A solution is a rational strategy $x$ within Euclidean distance $\delta$ of some normal-form proper equilibrium of $\Gamma$. This problem lies in FIXP$_a$ (Definition 2.7): it is total, and it reduces in polynomial time to the problem of finding a $\delta'$-approximation of a fixed point of an algebraic circuit mapping $[0,1]^N$ into itself.
--
--   The reduction is the paper's. A circuit of polynomial size computes the trembling parameter $\hat\epsilon=2^{-2^{m}}$ by repeated squaring, and its fixed points are $\hat\epsilon$-sequentially proper equilibria (Lemma 5.4). A near fixed point is decoded by a coordinate projection. In the one-player case, the effective form of Lemma 5.6 holds with an explicit single-exponential threshold, so no quantifier elimination is needed: every $\hat\epsilon$-sequentially proper strategy is within $d^3\hat\epsilon\le\delta/2$ of a proper equilibrium.
--
--   **Formalization Note** `nearPEProblem C` is the near-proper-equilibrium search problem restricted to games satisfying `C`; instances outside the class accept every answer. `InFIXPa R` means that `R` is total and `SearchReduces R fixpaProblem`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(1) and its proof (PDF p. 18), Definition 2.7 (PDF p. 8), Lemmas 5.4 and 5.6 (PDF pp. 16-17).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem fixpa_one_player : InFIXPa (nearPEProblem fun Γ => Γ.n = 1) := by sorry

end ProperEqExtensive.T57
