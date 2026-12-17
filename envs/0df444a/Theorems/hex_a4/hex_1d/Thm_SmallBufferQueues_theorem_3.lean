-- Prove2me | Theorems.hex_a4.hex_1d.Thm_SmallBufferQueues_theorem_3
-- name    : SmallBufferQueues.theorem_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:26:25.6073+00:00
-- url     : https://prove2.me/theorems/a41d5180-9900-535e-a17d-2ea5604e0598
-- title:
--   Theorem 3 (Lower Bound): uniform random sending is low-regret, unstable with k < n servers of capacity 1/n (corrected: the queue chooses)
-- statement:
--   Consider one queue with arrival probability $1/2$ facing $k\ge1$ servers, each of capacity (service probability) $1/n$, which sends every packet to a server chosen uniformly at random at each step. (a) For every $n\ge1$, this sending plan has low regret with high probability (the hypothesis of Theorem 1), from every initial state. (b) If $k<n$, the system is not stable, from any initial state. (c) Hence a capacity factor of $2$ is needed: for every $c<2$ there are $n,k$ with total capacity $\sum_j\mu_j=k/n>c\cdot\tfrac12=c\sum_i\lambda_i$ such that the system started empty is not stable although the plan has low regret with high probability.
--
--   Differences from the source:
--   - correction: Assume that the server chooses a uniform random server → the queue sends to a uniformly random server (uniformPlan); reason: typo: the proof (p. 8) says 'when the queue sends to a server'; only the queue chooses servers in the model
--   - reading: This sending plan will clearly satisfy the no-regret Condition 3 → HasLowRegretWHP S (uniformPlan k hk) x₀ 0; reason: the same low-regret hypothesis as Theorem 1, from which Condition 3 follows (Lemma 5)
--   - reading: we need at least n servers to make the solution stable proving a lower bound of 2 → (b) k < n ⇒ ¬ IsStable; (c) ∀ c < 2, an unstable low-regret instance with Σµ > c·Σλ; reason: 'need at least n servers' is instability for every k < n; the factor-2 bound is the existence of unstable instances for every factor below 2
--   - generalization: initial state not stated (the empty system) → any initial state x₀ in (a) and (b); (c) from the empty system; reason: specializes to the empty system
--   - encoding: capacity 1/n → n : ℕ, µ_j = 1/(n:ℝ), 0 < n in (a) (k < n gives n ≥ 2 in (b)); reason: excludes only the undefined 1/0
--   - encoding: Bernoulli arrivals and services, uniform choice among received packets → independent uniforms on [0,1] per step (pathLaw): arrival iff U < λ_i, success iff U < µ_j, tie-break by smallest uniform priority (ties, a null event, by index); reason: the same joint law; explicit randomness makes counterfactual rewards well defined
--   - encoding: expected number of packets → lower Lebesgue integral of the ℕ-valued count in ℝ≥0∞, bound C : ℝ≥0; reason: the count is nonnegative; no integrability side condition, same values
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Theorem 3, p. 8

import Mathlib
import Definitions.hex_f3.hex_3e.Def_SmallBufferQueues_IsStable
import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP
import Definitions.hex_92.hex_d0.Def_SmallBufferQueues_uniformPlan

/-!
Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2,
Theorem 3 (Lower Bound), p. 8.
-/

namespace SmallBufferQueues

/-- **Theorem 3 (Lower Bound)** (arXiv:2502.08898v2, p. 8). One queue with arrival probability
`1/2` faces `k ≥ 1` servers, each with capacity (service probability) `1/n`, and sends every packet
to a server chosen uniformly at random at each step (`uniformPlan`). Then
(a) this sending plan has low regret with high probability (the hypothesis of Theorem 1), from every
initial state;
(b) if `k < n` (fewer than `n` servers), the system is not stable, from any initial state;
(c) consequently a capacity factor of `2` is needed: for every `c < 2` there is such an instance with
total capacity `Σ_j µ_j > c · Σ_i λ_i` that is not stable (from the empty system) although the
queue's plan has low regret with high probability.

Formalization Note: the source's "Assume that the server chooses a uniform random server" is read
as the queue (the proof: "when the queue sends to a server"). Here `n` is the capacity denominator,
not a number of queues (there is one queue). -/
theorem theorem_3 :
    (∀ (n k : ℕ) (hk : 0 < k), 0 < n → ∀ (S : System 1 k), S.lam 0 = 1 / 2 →
      (∀ j, S.mu j = 1 / (n : ℝ)) → ∀ x₀ : State 1 k, HasLowRegretWHP S (uniformPlan k hk) x₀ 0) ∧
    (∀ (n k : ℕ) (hk : 0 < k), k < n → ∀ (S : System 1 k), S.lam 0 = 1 / 2 →
      (∀ j, S.mu j = 1 / (n : ℝ)) → ∀ x₀ : State 1 k, ¬ IsStable S (uniformPlan k hk) x₀) ∧
    (∀ c : ℝ, c < 2 → ∃ (n k : ℕ) (hk : 0 < k) (S : System 1 k), 0 < n ∧ S.lam 0 = 1 / 2 ∧
      (∀ j, S.mu j = 1 / (n : ℝ)) ∧ c * ∑ i, S.lam i < ∑ j, S.mu j ∧
      HasLowRegretWHP S (uniformPlan k hk) (State.empty 1 k) 0 ∧
      ¬ IsStable S (uniformPlan k hk) (State.empty 1 k)) := by sorry

end SmallBufferQueues
