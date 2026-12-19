-- Prove2me | Theorems.hex_86.hex_9b.Thm_ReputationExit_proposition_B1_single_crossing
-- name    : ReputationExit.proposition_B1_single_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:37.424804+00:00
-- url     : https://prove2.me/theorems/869b0883-1bff-5f2e-9378-138a970eb42b
-- title:
--   Patience effect: payoff-stream differences cross zero once and are single-crossing in δ
-- statement:
--   This is the single-crossing step in the **proof of Proposition B.1** (the patience effect) of Luo, *Reputation in the Shadow of Exit* (pp. 40–41).
--
--   Compare two commitment postures $c<c'$ with stage payoffs $v=v(a^*(c),c)>0$ and $v'=v(a^*(c'),c')>0$, and survival probabilities $f=f^*(c)$ and $f'=f^*(c')$ with $0<f<f'\le1$; Assumption 4 makes $f^*$ increasing. The difference between their period-$t$ payoff streams is
--   $$b_t=v'\,f'^{\,t+1}-v\,f^{\,t+1}.$$
--   Then:
--
--   1. **Single crossing from below:** there is $T\in\mathbb N$, possibly $0$, such that $b_t<0$ if and only if $t<T$.
--   2. **Single crossing in the discount factor:** for $0<\delta_1<\delta_2<1$,
--   $$\sum_{t\ge0}\delta_1^t\,b_t\ \ge\ 0\quad\Longrightarrow\quad \sum_{t\ge0}\delta_2^t\,b_t\ >\ 0 .$$
--
--   In the source, part 1 is the observation that $b_t\ge0\iff v'/v\ge(f/f')^{t+1}$, whose right-hand side decreases strictly in $t$. Part 2 is the conclusion the source draws from Lemma B.2. It shows that the value of the more aggressive posture, $\sum_t\delta^t v f^{t+1}$, is single-crossing in $(\delta,c)$, which yields Proposition B.1 by the Milgrom–Shannon theorem.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.2, Proof of Proposition B.1, pp. 40-41

import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Proposition B.1, pp. 40-41: the stream difference `b_t = v(c')f*(c')^{t+1} - v(c)f*(c)^{t+1}` crosses zero once from below, and its discounted sum is single-crossing in the discount factor. -/
theorem proposition_B1_single_crossing (v v' f f' : ℝ) (hv : 0 < v) (hv' : 0 < v') (hf : 0 < f) (hff : f < f')
    (hf' : f' ≤ 1) :
    (∃ T : ℕ, ∀ t : ℕ, v' * f' ^ (t + 1) - v * f ^ (t + 1) < 0 ↔ t < T) ∧
    ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
      0 ≤ ∑' t : ℕ, δ₁ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) →
      0 < ∑' t : ℕ, δ₂ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) := by sorry

end ReputationExit
