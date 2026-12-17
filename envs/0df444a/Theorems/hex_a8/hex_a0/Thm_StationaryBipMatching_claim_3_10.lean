-- Prove2me | Theorems.hex_a8.hex_a0.Thm_StationaryBipMatching_claim_3_10
-- name    : StationaryBipMatching.claim_3_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:42.203487+00:00
-- url     : https://prove2.me/theorems/a8a0927c-ea38-5c2a-b576-2c6d31fb363e
-- title:
--   Claim 3.10 — Balanced Greedy's queues dominate the weakly correlated chains
-- statement:
--   On the modified instance of Section 3.2 (Properties (i)–(v), binary queues), let $Q(t)$ be the evolution of the offline queues under Algorithm 2, with any tie-breaking rule, and $Q^{\rm weak}(t)$ the weakly correlated Markov chains of Definition 3.9, both started empty. Then $Q\succeq_{st}Q^{\rm weak}$ in the sense of Definition C.1.
--
--   Differences from the source:
--   - generalization: the instance produced by Instance Transformation and the binary-queue splitting, with ε' = b⁻¹(2ε) → any WeakSetting: an instance with TOP/BOT twins, a feasible (TLPon) solution and Properties (i), (ii), (iii), (v), with ε ∈ (0, 0.1) and any ε' > 0; reason: the proofs use only these properties; the transformed instance satisfies them, so the statement specializes to the paper's
--   - reading: Q(t), the queues of offline types under Algorithm 2; "match … arbitrarily" → the queue chain of Algorithm 2 under binary queues (arrivals blocked while a node waits), for every tie-breaking rule; reason: Property (v) is in force from p. 14 on; "arbitrarily" is read as for every choice
--   - reading: Definition C.1 coupled Markov chain → a coupled pure-jump system on the seed space, laws compared by finite-dimensional distributions; reason: as in Claim 2.6
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 3.10, p. 15; Definition 3.9, p. 15; Definition C.1, p. 30

import Definitions.hex_46.hex_80.Def_StationaryBipMatching_Weak

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Claim 3.10** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 3.10, p. 15). If `Q(t) = (Q_i(t))_{i∈I}` denotes the
evolution of queues of offline types under Algorithm 2, then `Q ⪰_st Q^weak`.

Formalization Note: on the modified instance (`WeakSetting`: Properties (i)–(v), binary queues),
`Q` is the queue chain of Algorithm 2 (`alg2System`), for every tie-breaking rule (the paper's
"arbitrarily"), and `Q^weak` is Definition 3.9 (`weakSystem`); both start empty. Dominance is
Definition C.1. -/
theorem claim_3_10 {m k : ℕ} (S : WeakSetting m k)
    (tie : Fin k → (Fin m → ℕ) → Finset (Fin m) → Fin m) (htie : WeakSetting.IsTieRule tie) :
    StochDominated seedLaw (fun t ω => jumpAt S.weakSystem ω t)
      seedLaw (fun t ω => jumpAt (S.alg2System tie) ω t) := by sorry

end StationaryBipMatching
