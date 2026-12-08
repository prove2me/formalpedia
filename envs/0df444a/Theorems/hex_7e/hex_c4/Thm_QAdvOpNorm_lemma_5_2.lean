-- Prove2me | Theorems.hex_7e.hex_c4.Thm_QAdvOpNorm_lemma_5_2
-- name    : QAdvOpNorm.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:20.029269+00:00
-- url     : https://prove2.me/theorems/7ec4d4d5-1cf8-5601-b7aa-40f85bfeb8bc
-- title:
--   Lemma 5.2: |⟨ψ|M_{E_PRG}|ψ⟩| ≤ min{1, √(⟨ψ|Λ|ψ⟩/N) + 2T²/N} and the size-restricted bound
-- statement:
--   Fix a $T$-query adversary for the PRG game with $H:[N]\to[M]$ ($N,M\ge1$). For every unit vector $|\psi\rangle$ on the purified-oracle register and any auxiliary registers, $|\langle\psi|M_{E_{PRG}}|\psi\rangle|\le\min\{1,\sqrt{\langle\psi|\Lambda|\psi\rangle/N}+2T^2/N\}$ (21). Consequently, for every integer $P\ge0$, $\|\Pi_{\le P}M_{E_{PRG}}\Pi_{\le P}\|_{op}\le\min\{1,\sqrt{P/N}+2T^2/N\}$ (22).
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: PRG as printed (Definition, p. 24) and its operator E^H_PRG built from the adversary's POVM elements → the purified Game PRG (coins as uniform superpositions in C, challenge/answer/Query registers in Pub) and E^H = gameOp, the operator of Theorem 3.3; reason: the printed operator equals Theorem 3.3's operator of this game (the coins are never touched by the adversary, so cross terms vanish); same experiment
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Lemma 5.2, p. 25

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Lemma 5.2 (arXiv:2609.37467v1, p. 25). Fix a `T`-query adversary (online algorithm) for the
PRG game with `H : [N] → [M]`. For every unit vector `|ψ⟩` on the purified-oracle register and any
auxiliary registers, `|⟨ψ|M_{E_PRG}|ψ⟩| ≤ min{1, √(⟨ψ|Λ|ψ⟩/N) + 2T²/N}` (21). Consequently, for
every integer `P ≥ 0`, `‖Π_{≤P} M_{E_PRG} Π_{≤P}‖_op ≤ min{1, √(P/N) + 2T²/N}` (22). -/
theorem lemma_5_2 (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (T : ℕ) (A : Type) [Fintype A]
    [DecidableEq A] (alg : OnlineAlg (prg N M hN hM).Pub T A) (halg : alg.WF) :
    (∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux] (ψ : ((Fin N → Fin M) × A) × Aux → ℂ),
      IsUnitVec ψ →
      ‖expect (tensorId Aux (purOp (prg N M hN hM) alg)) ψ‖ ≤
        min 1 (Real.sqrt ((expect (tensorId Aux (tensorId A (BaseModel.qrom N M hN hM).Lam))
          ψ).re / N) + 2 * (T : ℝ) ^ 2 / N)) ∧
    (∀ P : ℕ, sizeNorm ((BaseModel.qrom N M hN hM).projLe P) (purOp (prg N M hN hM) alg) ≤
      min 1 (Real.sqrt ((P : ℝ) / N) + 2 * (T : ℝ) ^ 2 / N)) := by sorry

end QAdvOpNorm
