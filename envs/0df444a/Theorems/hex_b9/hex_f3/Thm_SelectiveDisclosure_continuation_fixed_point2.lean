-- Prove2me | Theorems.hex_b9.hex_f3.Thm_SelectiveDisclosure_continuation_fixed_point2
-- name    : SelectiveDisclosure.continuation_fixed_point2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:55:04.327473+00:00
-- url     : https://prove2.me/theorems/b9f3b6ce-8ce2-54fa-ad36-0aeae8c63698
-- title:
--   Continuation fixed point with a best-replying highest type
-- statement:
--   This is a finite-dimensional equilibrium-existence result for the continuation game that follows an off-path initial experiment, when the receiver's belief at the pooling information set (nothing additional disclosed) is pinned by Bayes' rule.
--
--   Let $u^s : A \to \mathbb R$ be the sender's payoff and $A^*(\pi)$ the receiver's best replies at a belief $\pi$. Let $Y$ be a normed real vector space and let $K \subseteq Y$ be nonempty, compact and convex; $K$ is the strategy set of a further sender type. Let $f(v, y)$ be that type's payoff when the pooling value is $v$; we assume $f$ is jointly continuous and concave in $y$ on $K$ for every fixed $v$. Let $\beta(c, y) \in \mathbb R^\Theta$ be a jointly continuous (unnormalized) receiver belief at the pooling set, depending on the concealment profile $c \in [0,1]^\Theta$ of the revealing types and on $y$. Let $w \in \mathbb R^\Theta$ give the revealing types' payoff from disclosing each state.
--
--   Then there exist $\lambda \in \Delta(A)$, $c \in [0,1]^\Theta$ and $y \in K$ such that, writing $v = \sum_a \lambda(a)\,u^s(a)$,
--
--   1. every action in the support of $\lambda$ is a best reply to $\beta(c, y)$;
--   2. $c(\theta) = 1$ whenever $w(\theta) < v$, and $c(\theta) = 0$ whenever $w(\theta) > v$;
--   3. $y$ maximizes $f(v, \cdot)$ over $K$:
--   $$
--   f(v, y') \le f(v, y) \qquad \text{for all } y' \in K .
--   $$
--
--   In the selective-disclosure game, $\lambda$ is the receiver's mixed reply when nothing additional is disclosed, $c(\theta)$ is the probability that a type that has revealed the state $\theta$ conceals it, and $y$ is the obedient recommendation split of the highest type, whose payoff is linear in the split and depends on the pooling value $v$. The result extends the continuation fixed point (theorem `SelectiveDisclosure.continuation_fixed_point`) to type distributions with a highest type.
--
--   **Formalization Note.** The proof applies the Kakutani–Fan–Glicksberg theorem (`FanGlicksberg.kakutani_fan_glicksberg`) on the compact convex set $\Delta(A) \times [0,1]^\Theta \times K$. Upper hemicontinuity is checked through sequences, and convexity of the best-reply set comes from concavity of $f(v, \cdot)$.
-- source:
--   Dai, Fudenberg, Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, footnote 10 (p. 10) and Appendix C/G: equilibrium continuation after initial deviations; existence of the continuation equilibrium via Kakutani-Fan-Glicksberg (Fan 1952, Glicksberg 1952).

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure

theorem continuation_fixed_point2 {Θ A Y : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (E : Environment Θ A) (K : Set Y)
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKconv : Convex ℝ K) (f : ℝ → Y → ℝ)
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) (hfc : ∀ v, ConcaveOn ℝ K (f v))
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2)
    (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ) (y : Y), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧ y ∈ K ∧ (∀ a, l a ≠ 0 → a ∈ E.Astar (β c y)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧ (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) ∧
      (∀ y' ∈ K, f (∑ a, l a * E.us a) y' ≤ f (∑ a, l a * E.us a) y) := by sorry

end SelectiveDisclosure
