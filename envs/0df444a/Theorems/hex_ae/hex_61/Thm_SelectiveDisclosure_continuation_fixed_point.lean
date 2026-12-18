-- Prove2me | Theorems.hex_ae.hex_61.Thm_SelectiveDisclosure_continuation_fixed_point
-- name    : SelectiveDisclosure.continuation_fixed_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:01:30.617423+00:00
-- url     : https://prove2.me/theorems/ae61e837-4078-5861-b8dc-9eee1a3f7cb3
-- title:
--   Fixed point for the continuation game after an initial deviation
-- statement:
--   Let $\Theta$ and $A$ be finite with $A\neq\emptyset$, let $u^s:A\to\mathbb R$ and $u^r:\Theta\times A\to\mathbb R$ be the payoffs, and let $A^*(\mu)=\arg\max_{a}\sum_\theta\mu(\theta)u^r(\theta,a)$ be the receiver's best replies to a (possibly unnormalized) belief vector $\mu\in\mathbb R^\Theta$. Let
--
--   1. $\beta:[0,1]^\Theta\to\mathbb R^\Theta$ be a continuous map, sending a concealment profile $c$ to the receiver's (unnormalized) belief at the deviation information set, and
--   2. $w\in\mathbb R^\Theta$ be a vector of disclosure payoffs.
--
--   Then there are a mixed receiver action $\lambda\in\Delta(A)$ and a concealment profile $c\in[0,1]^\Theta$ such that, writing $v=\sum_a\lambda(a)u^s(a)$,
--
--   $$
--   \operatorname{supp}\lambda\subseteq A^*(\beta(c)),\qquad w(\theta)<v\ \Rightarrow\ c(\theta)=1,\qquad v<w(\theta)\ \Rightarrow\ c(\theta)=0 .
--   $$
--
--   This is the fixed point of a continuation game after a deviation to an off-path initial experiment $x'$. Type $0$ must stop at $[x']$, while strategic types reveal the state and then disclose it or conceal it. The receiver's belief at $[x']$ is $\beta(c)(\theta)\propto\hat\pi_{x'}(\theta)\big(p(0)+(1-p(0))c(\theta)\big)$. It depends on how often the strategic types conceal, and their concealment depends on the receiver's reply there. The source's existence arguments (Theorem 1, footnote 10, Theorem 3) need such continuation equilibria but do not construct them.
--
--   **Formalization Note.** The proof applies the Kakutani–Fan–Glicksberg fixed point theorem (platform theorem `FanGlicksberg.kakutani_fan_glicksberg`) on $\Delta(A)\times[0,1]^\Theta$.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Theorem 1 (pp. 9-10) and footnote 10 (p. 10): equilibrium construction off the path; fills the existence of continuation equilibria after deviations to other initial experiments (mission comment 32f1b62b)

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure

theorem continuation_fixed_point {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (β : (Θ → ℝ) → (Θ → ℝ)) (hβ : Continuous β)
    (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧ (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧
      (∀ a, l a ≠ 0 → a ∈ E.Astar (β c)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧
      (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) := by sorry

end SelectiveDisclosure
