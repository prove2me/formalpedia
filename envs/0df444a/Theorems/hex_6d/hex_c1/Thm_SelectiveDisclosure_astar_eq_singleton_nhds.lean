-- Prove2me | Theorems.hex_6d.hex_c1.Thm_SelectiveDisclosure_astar_eq_singleton_nhds
-- name    : SelectiveDisclosure.astar_eq_singleton_nhds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:55:53.292001+00:00
-- url     : https://prove2.me/theorems/6dc1cb53-ff63-52f7-a317-c4317e10c35c
-- title:
--   Unique best replies are locally stable
-- statement:
--   Let $\Theta$ and $A$ be finite, and let $u^r(\theta,a)$ be the receiver's payoff. For a vector $\pi\in\mathbb R^\Theta$ write
--   $$
--   A^*(\pi)=\operatorname*{argmax}_{a\in A}\ \sum_{\theta}\pi(\theta)\,u^r(\theta,a)
--   $$
--   for the receiver's set of best replies. If $A^*(\pi)=\{a\}$ is a singleton, then there is a radius $r>0$ such that
--   $$
--   A^*(\pi')=\{a\}\qquad\text{for every }\pi'\text{ with }\|\pi'-\pi\|\le r .
--   $$
--
--   This is the "strict radius" used in the approximation step of Theorem 3: the beliefs produced by Assumption 1 have a unique best reply, and every belief close enough to them (in particular every belief of a small face-ball around them) induces the same action, hence the same sender payoff.
--
--   **Formalization Note** The norm is the sup norm on `Θ → ℝ`. The statement holds for arbitrary real vectors, not only probability vectors, since the receiver's payoffs are linear in $\pi$.
-- source:
--   Dai--Fudenberg--Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 3.1 (p. 7-8) and Assumption 1 (p. 8); auxiliary for the proof of Theorem 3

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure

/-- A unique receiver best reply is locally stable: if `A*(π) = {a}` then `A*(π') = {a}` for every
`π'` in a closed ball around `π`. -/
theorem astar_eq_singleton_nhds {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (π : Θ → ℝ) (a : A) (h : E.Astar π = {a}) :
    ∃ r > 0, ∀ π' : Θ → ℝ, ‖π' - π‖ ≤ r → E.Astar π' = {a} := by sorry

end SelectiveDisclosure
