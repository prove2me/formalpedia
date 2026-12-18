-- Prove2me | Theorems.hex_99.hex_eb.Thm_QAdvOpNorm_theorem_4_2
-- name    : QAdvOpNorm.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:46.954609+00:00
-- url     : https://prove2.me/theorems/99eb2490-b188-56b9-ac53-926fc9630d25
-- title:
--   Theorem 4.2 (generic salting): δ^QAI_{G_S} = O(ν_G(T) + Sr/K), ε^QAI_{G_S} = O(ε_G(T) + √(Sr/K))
-- statement:
--   Put $r:=2(T_{\mathrm{Sample}}+T+T_{\mathrm{Verify}})$. There is a universal constant $C>0$ such that for every base game $G$ in the QROM or QRPM (each Query call makes at most one oracle query), all $T,S\ge0$ and every salt-space size $K\ge1$:
--   (i) if the base search game has uniform success probability at most $\nu_G(T)$, then $\delta^{QAI}_{G_S}(S,T)\le C(\nu_G(T)+Sr/K)$;
--   (ii) if the base decision game has uniform advantage at most $\varepsilon_G(T)$, then $\varepsilon^{QAI}_{G_S}(S,T)\le C(\varepsilon_G(T)+\sqrt{Sr/K})$.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: G_S (Definition 4.1): s ← [K], Sample^{H_s}, Query_S((s,t),(s′,x)) = Query^{H_s}(t,x) if s′ = s else H_{s′}(x), Verify^{H_s} → saltedGame G K: salt s in C (amplitude K^{−1/2}), copied into the public challenge and the adversary's query-salt register s′; a Query_S call runs the base call on H_s if s′ = s, otherwise one query of H_{s′} on a direct query register (x, u) of Pub; reason: for a general base game the Query^{H_s} registers live in the base public register; the separate direct register carries the H_{s′}(x) queries; the adversary can swap registers, so the experiments are the same
--   - encoding: = O(·) → ∃ C : ℝ, 0 < C ∧ ∀ (parameters), … ≤ C · (·); reason: O(·) with a universal constant, quantified before every parameter
--   - reading: "the base search game has uniform success probability at most ν_G(T)" / "the base decision game has uniform advantage at most ε_G(T)" → IsUniformBound G T ν: every online algorithm with at most T Query calls started from an oracle-independent input state ρ (no advice, no offline queries) has advantage ≤ ν (resp. ε); reason: this is the uniform-security experiment that Lemma 4.3(i) produces and Eqs. (14), (17) use (p. 21–22)
--   - encoding: two O(·) statements (i), (ii) → one constant C for both items; reason: take the larger of the two constants; equivalent
--   - encoding: salt space [K] → parameters N, M (K) are naturals with 0 < N, 0 < M (0 < K); reason: the paper's N, M, K ≥ 1 (p. 25: "For all K, N, M ≥ 1")
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Theorem 4.2, p. 21

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Theorem 4.2 (Generic salting; arXiv:2609.37467v1, p. 21). Put
`r := 2(T_Sample + T + T_Verify)`. There is a universal constant `C > 0` such that for every base
game `G` in the QROM or QRPM (each `Query` call makes at most one oracle query), all `T, S ≥ 0` and
every salt-space size `K ≥ 1`:
(i) if the base search game has uniform success probability at most `ν_G(T)`, then
`δ^QAI_{G_S}(S, T) ≤ C (ν_G(T) + Sr/K)`, i.e. `= O(ν_G(T) + Sr/K)`;
(ii) if the base decision game has uniform advantage at most `ε_G(T)`, then
`ε^QAI_{G_S}(S, T) ≤ C (ε_G(T) + √(Sr/K))`, i.e. `= O(ε_G(T) + √(Sr/K))`. -/
theorem theorem_4_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : BaseModel) (G : Game Ω.space), G.WF →
      ∀ (T S K : ℕ) (hK : 0 < K) (ν ε : ℝ),
        (G.kind = .search → IsUniformBound G T ν →
          advQAI (saltedGame G K hK) S T ≤ C * (ν + (S * G.r T : ℝ) / K)) ∧
        (G.kind = .decision → IsUniformBound G T ε →
          advQAI (saltedGame G K hK) S T ≤ C * (ε + Real.sqrt ((S * G.r T : ℝ) / K))) := by sorry

end QAdvOpNorm
