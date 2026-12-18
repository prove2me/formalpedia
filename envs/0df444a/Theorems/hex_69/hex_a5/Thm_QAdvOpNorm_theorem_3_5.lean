-- Prove2me | Theorems.hex_69.hex_a5.Thm_QAdvOpNorm_theorem_3_5
-- name    : QAdvOpNorm.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:37.947396+00:00
-- url     : https://prove2.me/theorems/69a52ae7-9bf3-5ff5-9ae5-82aab9fb2d5d
-- title:
--   Theorem 3.5: Adv^BF_G(P, T) = sup_A ‖Π_{≤P} M_{E_A} Π_{≤P}‖_op, and per algorithm
-- statement:
--   Fix a game $G$ (QROM or QRPM) and integers $P,T\ge0$. For each online algorithm $A$ making at most $T$ queries through Query$^H$ with induced game-operator family $E_A$: $\mathrm{Adv}^{BF}_G(P,T)=\sup_A\|\Pi_{\le P}M_{E_A}\Pi_{\le P}\|_{op}$, the supremum over all such online algorithms and their input-register choices; and for each fixed online algorithm, $\|\Pi_{\le P}M_{E_A}\Pi_{\le P}\|_{op}$ equals the optimal bit-fixing advantage over offline phases making at most $P$ queries.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: Λ = Σ_{j=1}^{N} jΠ_{=j} (functions), Λ^perm = Σ_{j=1}^{N−1} jΠ^perm_{=j} → BaseModel.Lam = Σ_{j=0}^{N} j Π_{=j}; reason: the j = 0 term vanishes and Π^perm_{=N} = 0 because L^perm_{N−1} is the whole space; same operator
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Theorem 3.5, p. 16

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Theorem 3.5 (Size-restricted operator norm and bit-fixing model; arXiv:2609.37467v1, p. 16).
Fix a game `G = (C)` (QROM or QRPM) and integers `P, T ≥ 0`. For each online algorithm `A` making
at most `T` queries through `Query^H`, let `E_A` be its induced game-operator family. Then
`Adv^BF_G(P, T) = sup_A ‖Π_{≤P} M_{E_A} Π_{≤P}‖_op` (6), the supremum over all such online
algorithms and their input-register choices; and for each fixed online algorithm, its
database-size-restricted operator norm equals the optimal bit-fixing advantage over offline phases
making at most `P` queries. -/
theorem theorem_3_5 (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (P T : ℕ) :
    advBF G P T = opSup Ω G P T ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
      sizeNorm (Ω.projLe P) (purOp G alg) =
        sSup {x | ∃ off : Offline Ω.space A P, off.WF ∧ 0 < off.postProb ∧
          x = advOf G.kind (winBF G alg off)} := by sorry

end QAdvOpNorm
