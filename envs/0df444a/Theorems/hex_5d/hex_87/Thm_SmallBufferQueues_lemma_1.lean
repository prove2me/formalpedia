-- Prove2me | Theorems.hex_5d.hex_87.Thm_SmallBufferQueues_lemma_1
-- name    : SmallBufferQueues.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:13.218829+00:00
-- url     : https://prove2.me/theorems/5d878e6f-3298-5137-82d2-886dbc101db2
-- title:
--   Lemma 1: one queue, two servers with µ = 1/2 — stability even with full coordination needs λ < 23/24
-- statement:
--   Consider one queue with arrival probability $\lambda$ and two servers, each with service probability $\mu=1/2$. If the system is stable (Definition 1) under some schedule — even a fully coordinated one that sees the whole history and chooses the server of every packet — then $\lambda<23/24$.
--
--   Differences from the source:
--   - generalization: initial state not stated (the empty system) → any initial state x₀; reason: the conclusion holds from every initial state; specializes to the empty system
--   - reading: even with full coordination → any measurable Policy 1 2 (choice may depend on all past randomness, the current arrival and private randomness; every held packet is sent); reason: a fully coordinated schedule chooses the server of each packet with full information; the model of Section 2 always sends
--   - encoding: Bernoulli arrivals and services, uniform choice among received packets → independent uniforms on [0,1] per step (pathLaw): arrival iff U < λ_i, success iff U < µ_j, tie-break by smallest uniform priority (ties, a null event, by index); reason: the same joint law; explicit randomness makes counterfactual rewards well defined
--   - encoding: expected number of packets → lower Lebesgue integral of the ℕ-valued count in ℝ≥0∞, bound C : ℝ≥0; reason: the count is nonnegative; no integrability side condition, same values
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Lemma 1, p. 4

import Mathlib
import Definitions.hex_f3.hex_3e.Def_SmallBufferQueues_IsStable

/-!
Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2,
Lemma 1, p. 4.
-/

namespace SmallBufferQueues

/-- **Lemma 1** (arXiv:2502.08898v2, p. 4). One queue and two servers, each with service
probability `µ = 1/2`: if the system is stable under some schedule, even a fully coordinated one
(any non-anticipating randomized rule that sees the whole history and chooses the server of every
packet), from any initial state, then the arrival probability satisfies `λ < 23/24`.

Formalization Note: the schedule ranges over every measurable `Policy 1 2` (which may depend on the
whole past randomness, hence on the full state and history); the initial state is arbitrary (the
source does not fix one; for the empty system this is the source's claim). -/
theorem lemma_1 (S : System 1 2) (hmu : ∀ j, S.mu j = 1 / 2) (π : Policy 1 2)
    (hπ : π.IsMeasurable) (x₀ : State 1 2) (hstable : IsStable S π x₀) :
    S.lam 0 < 23 / 24 := by sorry

end SmallBufferQueues
