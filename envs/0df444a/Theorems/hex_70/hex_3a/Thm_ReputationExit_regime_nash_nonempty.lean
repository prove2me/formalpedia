-- Prove2me | Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty
-- name    : ReputationExit.regime_nash_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:40:21.60665+00:00
-- url     : https://prove2.me/theorems/703a021f-79a1-5d2a-b275-3759ed26eccc
-- title:
--   Existence of equilibrium in the dissidents' game: $N(\gamma)\neq\emptyset$
-- statement:
--   Consider the regime-change global game of Section 5 at a noise level $\varsigma>0$ at which Assumption 3 (informational regularity) holds. Let $C\subseteq[0,c_s]$ be a set of punishments and let $\gamma$ be any probability distribution on $C$. Then the dissidents' game against $\gamma$ has a Nash equilibrium:
--
--   $$
--   N(\gamma)\neq\emptyset .
--   $$
--
--   More precisely, writing $\bar c=\sum_{c\in C}\gamma(c)\,c$ for the mean punishment and $\Phi(y)$ for the interim gain from attacking at signal $y$ when everybody uses the cutoff strategy $s(x)=\mathbf 1\{x<y\}$, an equilibrium is given by
--
--   1. the cutoff strategy $\mathbf 1\{x<y\}$ at any zero $y$ of $\Phi$ (the indifference condition $U_i(c,x^*(c),x^*(c))=0$ of the proof of Proposition 5);
--   2. "everybody attacks" if $\Phi>0$ everywhere;
--   3. "nobody attacks" if $\Phi<0$ everywhere.
--
--   The general model of Section 2 requires the short-run Nash correspondence $N(\gamma)$ to be nonempty at every long-run mixed action; this result verifies that standing requirement for the regime-change game of Section 5, for every noise level (not only small ones) and every mixed punishment with nonnegative bounded support.
--
--   **Formalization Note** The short-run Nash correspondence at $\gamma$ is the set of attack profiles $\pi:\mathbb R\to[0,1]$ such that, at every signal, a strictly positive expected gain $\sum_c\gamma(c)\,U(c,\pi,x)$ forces $\pi(x)=1$ and a strictly negative one forces $\pi(x)=0$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1 p. 21 ("Proposition 5 implies ... that N(c) is single-valued"; "the globalized game satisfies the assumptions of the general model") and Proof of Proposition 5, p. 35 ("In equilibrium, it must be that Ui(c,x*(c),x*(c)) = 0")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem regime_nash_nonempty (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {C : Set ℝ} {cs : ℝ} (hC : C ⊆ Set.Icc 0 cs) (γ : PMF C) :
    (G.nash ς γ).Nonempty := by sorry
