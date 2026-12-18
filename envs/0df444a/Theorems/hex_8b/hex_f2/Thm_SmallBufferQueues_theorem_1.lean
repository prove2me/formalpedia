-- Prove2me | Theorems.hex_8b.hex_f2.Thm_SmallBufferQueues_theorem_1
-- name    : SmallBufferQueues.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:26:40.287124+00:00
-- url     : https://prove2.me/theorems/8bf24a9c-0f47-5cc0-83f3-512755071ea8
-- title:
--   Theorem 1: low-regret queues keep the small-buffer system stable when Σλ < Σµ/3 and λ_i < 1/2
-- statement:
--   In the system of $n$ queues and $m$ servers with single-packet buffers, assume $\sum_i\lambda_i<\frac13\sum_j\mu_j$, $\lambda_i<\frac12$ for all $i$, and that every queue's (history-dependent, possibly randomized) server-selection rule has low regret with high probability. Then the system is stable: there is a constant $C$, independent of time, with $\mathbb E[\text{number of packets in the queues and buffers at time } t]\le C$ for every $t$.
--
--   Differences from the source:
--   - reading: all queues use a form of learning guaranteeing low regret with high probability (p. 7: Pr[R_T ≤ ϵ(T)] > 1 − η) → ∀ i, HasLowRegretWHP: ∀ η > 0, ∃ ϵ = o(T), ∀ T k, a.s. Pr[regret over [kT,(k+1)T) ≤ ϵ(T) | history at kT] > 1 − η; reason: the proof applies the bound to every consecutive T-period, conditionally on its start (Condition 3, Lemma 5, Theorem 2's conditional drift)
--   - generalization: each queue runs its own learning algorithm (bandit or full feedback) → one measurable Policy n m whose choices may depend on the whole past randomness, the current arrivals and private randomness; reason: contains every decentralized bandit or full-feedback learner; the proof uses only the regret guarantee
--   - generalization: initial state not stated (the proof's potential starts at 0: the empty system) → any initial state x₀ (C may depend on it); reason: specializes to the empty system
--   - encoding: Bernoulli arrivals and services, uniform choice among received packets → independent uniforms on [0,1] per step (pathLaw): arrival iff U < λ_i, success iff U < µ_j, tie-break by smallest uniform priority (ties, a null event, by index); reason: the same joint law; explicit randomness makes counterfactual rewards well defined
--   - encoding: expected number of packets → lower Lebesgue integral of the ℕ-valued count in ℝ≥0∞, bound C : ℝ≥0; reason: the count is nonnegative; no integrability side condition, same values
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Theorem 1, p. 5

import Mathlib
import Definitions.hex_f3.hex_3e.Def_SmallBufferQueues_IsStable
import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP

/-!
Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2,
Theorem 1, p. 5.
-/

namespace SmallBufferQueues

/-- **Theorem 1** (arXiv:2502.08898v2, p. 5). In the system of `n` queues and `m` servers with
single-packet buffers, if `Σ_i λ_i < (1/3) Σ_j µ_j`, `λ_i < 1/2` for every queue `i`, and every
queue's sending rule has low regret with high probability (p. 7, per period, conditionally on the
history), then the system is stable: the expected number of packets in the queues and buffers is
bounded by one constant at all times.

Formalization Note: the sending rules are one measurable `Policy n m` for all queues (each queue's
choice may depend on the whole past, which covers bandit and full feedback and fully coordinated
rules alike); the initial state `x₀` is arbitrary (the source's proof starts from the empty system;
the constant may depend on `x₀`). -/
theorem theorem_1 {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable)
    (x₀ : State n m) (hcap : ∑ i, S.lam i < (1 / 3) * ∑ j, S.mu j)
    (hlam : ∀ i, S.lam i < 1 / 2) (hreg : ∀ i, HasLowRegretWHP S π x₀ i) :
    IsStable S π x₀ := by sorry

end SmallBufferQueues
