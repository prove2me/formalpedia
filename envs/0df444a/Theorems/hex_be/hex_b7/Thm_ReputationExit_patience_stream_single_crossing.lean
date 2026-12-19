-- Prove2me | Theorems.hex_be.hex_b7.Thm_ReputationExit_patience_stream_single_crossing
-- name    : ReputationExit.patience_stream_single_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:46:37.872047+00:00
-- url     : https://prove2.me/theorems/beb77b64-fab2-58b9-b547-c33871819a9c
-- title:
--   Patience effect: the stream $v'f'^{t+1}-vf^{t+1}$ crosses zero once, and its discounted sum is single crossing in $\delta$
-- statement:
--   The single-crossing step in the proof of the Patience Effect (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.2, proof of Proposition B.1, pp. 40–41).
--
--   **Setting.** Compare two commitment postures $c<c'$ of the long-run player. Let $v=v(a^*(c),c)>0$ and $v'=v(a^*(c'),c')>0$ be the stage payoffs they earn against the short-run players' worst replies. Let $f=f^*(c)$ and $f'=f^*(c')$ be the corresponding survival probabilities, with $0<f<f'\le1$ as Assumption 4 requires. The period-$t$ difference in payoffs is
--
--   $$
--   b_t=v'\,f'^{\,t+1}-v\,f^{\,t+1},\qquad t=0,1,2,\dots
--   $$
--
--   **Statement.**
--
--   1. **Single crossing in $t$.** There is $T\in\mathbb N$ (possibly $0$) such that $b_t<0$ if and only if $t<T$.
--   2. **Closed form.** For every discount factor $\delta\in[0,1)$,
--   $$
--   \sum_{t=0}^\infty \delta^t b_t=\frac{v'f'}{1-\delta f'}-\frac{vf}{1-\delta f}.
--   $$
--   3. **Single crossing in $\delta$.** If $0\le\delta_1<\delta_2<1$, then
--   $$
--   \sum_{t=0}^\infty\delta_1^t b_t\ge 0\ \Longrightarrow\ \sum_{t=0}^\infty\delta_2^t b_t>0 .
--   $$
--
--   Part 1 is the observation on p. 40 that $b_t\ge0$ if and only if $v'/v\ge (f/f')^{t+1}$, whose right-hand side lies in $(0,1)$ and strictly decreases in $t$. Part 3 is the conclusion the paper draws from Lemma B.2. It says the long-run player's objective $\sum_t\delta^t v(a^*(c),c)f^*(c)^{t+1}$ has single crossing differences in $(\delta,c)$, which is the hypothesis of the Milgrom–Shannon comparative statics theorem used to show that the Stackelberg set $c^*(\delta)$ increases with patience.
--
--   **Relation to other results.** Parts 1 and 3 restate [proposition_B1_single_crossing](p2m:theorem/869b0883-1bff-5f2e-9378-138a970eb42b) on the closed range $0\le\delta_1$. Part 2, the closed form of the discounted difference, is new here.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.2, proof of Proposition B.1 (Patience Effect), pp. 40-41 (definition of b_t and the unique crossing time T; application of Lemma B.2)

import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.2, proof of Proposition B.1, pp. 40-41: for stage payoffs v, v' > 0 and survival probabilities 0 < f < f' ≤ 1, the difference stream b_t = v' f'^(t+1) - v f^(t+1) is negative exactly before some T; its discounted sum is v'f'/(1-δf') - vf/(1-δf); and that sum is single crossing in δ (nonnegative at δ₁ implies positive at every δ₂ > δ₁). -/
theorem patience_stream_single_crossing (v v' f f' : ℝ) (hv : 0 < v) (hv' : 0 < v') (hf : 0 < f) (hff : f < f') (hf' : f' ≤ 1) :
    (∃ T : ℕ, ∀ t : ℕ, v' * f' ^ (t + 1) - v * f ^ (t + 1) < 0 ↔ t < T) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      HasSum (fun t : ℕ => δ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)))
        (v' * f' / (1 - δ * f') - v * f / (1 - δ * f))) ∧
    (∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → δ₁ < δ₂ → δ₂ < 1 →
      0 ≤ ∑' t : ℕ, δ₁ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1)) →
      0 < ∑' t : ℕ, δ₂ ^ t * (v' * f' ^ (t + 1) - v * f ^ (t + 1))) := by sorry

end ReputationExit
