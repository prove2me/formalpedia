-- Prove2me | Theorems.hex_ce.hex_65.Thm_QAdvOpNorm_theorem_5_11
-- name    : QAdvOpNorm.theorem_5_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:29.638685+00:00
-- url     : https://prove2.me/theorems/ce65046d-38d9-53ff-826f-1bd3b1250ded
-- title:
--   Theorem 5.11: δ^QAI_OWF(S, T) = O((S(T + 1) + (T + 1)²)/min{N, M})
-- statement:
--   For all integers $S,T\ge0$ (and $N,M\ge1$), $\delta^{QAI}_{OWF}(S,T)=O((S(T+1)+(T+1)^2)/\min\{N,M\})$: there is a universal $C>0$ with $\delta^{QAI}_{OWF}(S,T)\le C(S(T+1)+(T+1)^2)/\min\{N,M\}$.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: OWF as printed (Definition, p. 27) and its operator E^H_OWF built from the adversary's POVM elements → the purified Game OWF (coins as uniform superpositions in C, challenge/answer/Query registers in Pub) and E^H = gameOp, the operator of Theorem 3.3; reason: the printed operator equals Theorem 3.3's operator of this game (the coins are never touched by the adversary, so cross terms vanish); same experiment
--   - encoding: = O(·) → ∃ C : ℝ, 0 < C ∧ ∀ (parameters), … ≤ C · (·); reason: O(·) with a universal constant, quantified before every parameter
--   - encoding: H : [N] → [M] → parameters N, M (K) are naturals with 0 < N, 0 < M (0 < K); reason: the paper's N, M, K ≥ 1 (p. 25: "For all K, N, M ≥ 1")
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Theorem 5.11, p. 28

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Theorem 5.11 (QAI bound for the OWF game; arXiv:2609.37467v1, p. 28). For all integers
`S, T ≥ 0`, `δ^QAI_OWF(S, T) = O((S(T + 1) + (T + 1)²)/min{N, M})`: there is a universal `C > 0`
with `δ^QAI_OWF(S, T) ≤ C (S(T + 1) + (T + 1)²)/min{N, M}` for all `N, M ≥ 1`. -/
theorem theorem_5_11 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (S T : ℕ),
      advQAI (owf N M hN hM) S T ≤
        C * ((S : ℝ) * (T + 1) + ((T : ℝ) + 1) ^ 2) / ((min N M : ℕ) : ℝ) := by sorry

end QAdvOpNorm
