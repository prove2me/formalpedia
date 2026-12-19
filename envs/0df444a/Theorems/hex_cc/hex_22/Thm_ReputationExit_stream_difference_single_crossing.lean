-- Prove2me | Theorems.hex_cc.hex_22.Thm_ReputationExit_stream_difference_single_crossing
-- name    : ReputationExit.stream_difference_single_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:42:31.704706+00:00
-- url     : https://prove2.me/theorems/cc22f1f7-ba83-5a9b-8664-f89f7e0d67ca
-- title:
--   Payoff-stream difference crosses zero once from below
-- statement:
--   This is the single-crossing property of the payoff-stream difference in the proof of Proposition B.1 (the patience effect). It is the hypothesis under which Lemma B.2 is applied.
--
--   Let $c' > c$ be two long-run actions, let $V = v(a^*(c), c) > 0$ and $V' = v(a^*(c'), c') > 0$ be the corresponding flow payoffs, and let $0 < F = f^*(c) < F' = f^*(c')$ be the survival probabilities ($f^*$ is strictly increasing by Assumption 4). Define
--   $$b_t = V' F'^{\,t+1} - V F^{\,t+1}, \qquad t = 0, 1, 2, \ldots$$
--   Then:
--
--   1. for every $t$,
--   $$b_t \ge 0 \iff \frac{V'}{V} \ge \Big(\frac{F}{F'}\Big)^{t+1};$$
--   2. there is $T \in \mathbb N$ (possibly $0$) such that $b_t < 0$ if and only if $t < T$.
--
--   Since $F/F' \in (0,1)$, the right-hand side in part 1 is strictly decreasing in $t$ and tends to $0$. So the inequality holds from some first index $T$ onward. This is exactly the sign pattern assumed in Lemma B.2, which then shows that the discounted difference $\sum_t \delta^t b_t$ is single-crossing in $\delta$.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Supplemental Appendix B.2, proof of Proposition B.1, pp. 40-41: "b_t ≥ 0 ⟺ v(a*(c′),c′)/v(a*(c),c) ≥ (f*(c)/f*(c′))^{t+1} ... Thus, there exists a unique T (possibly 0) at which the inequality holds for all t ≥ T"

import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace ReputationExit

theorem stream_difference_single_crossing {V V' F F' : ℝ} (hV : 0 < V) (hV' : 0 < V')
    (hF : 0 < F) (hFF : F < F') :
    (∀ t : ℕ, 0 ≤ V' * F' ^ (t + 1) - V * F ^ (t + 1) ↔ (F / F') ^ (t + 1) ≤ V' / V) ∧
    ∃ T : ℕ, ∀ t : ℕ, V' * F' ^ (t + 1) - V * F ^ (t + 1) < 0 ↔ t < T := by sorry
