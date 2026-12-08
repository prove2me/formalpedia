-- Prove2me | Theorems.hex_6f.hex_f7.Thm_QAdvOpNorm_lemma_5_14
-- name    : QAdvOpNorm.lemma_5_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:51.458382+00:00
-- url     : https://prove2.me/theorems/6ff75271-39dc-5c17-8d19-33b7394d32a9
-- title:
--   Lemma 5.14: ⟨ψ|M_{E_PermInv}|ψ⟩ ≤ min{1, C_perm(⟨ψ|Λ^perm|ψ⟩ + (T + 1)²)/N} and the size-restricted bound
-- statement:
--   There is a universal constant $C_{perm}>0$ such that for all $N\ge1$, every $T$-query adversary for the permutation inversion game and every unit vector $|\psi\rangle$ on the purified-oracle and auxiliary registers, $\langle\psi|M_{E_{PermInv}}|\psi\rangle\le\min\{1,C_{perm}(\langle\psi|\Lambda^{perm}|\psi\rangle+(T+1)^2)/N\}$. Consequently, for every integer $P\ge0$, $\|\Pi^{perm}_{\le P}M_{E_{PermInv}}\Pi^{perm}_{\le P}\|_{op}\le\min\{1,C_{perm}(P+(T+1)^2)/N\}$.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: PermInv as printed (Definition, p. 28) and its operator E^H_PermInv built from the adversary's POVM elements → the purified Game PermInv (coins as uniform superpositions in C, challenge/answer/Query registers in Pub) and E^H = gameOp, the operator of Theorem 3.3; reason: the printed operator equals Theorem 3.3's operator of this game (the coins are never touched by the adversary, so cross terms vanish); same experiment
--   - encoding: Λ = Σ_{j=1}^{N} jΠ_{=j} (functions), Λ^perm = Σ_{j=1}^{N−1} jΠ^perm_{=j} → BaseModel.Lam = Σ_{j=0}^{N} j Π_{=j}; reason: the j = 0 term vanishes and Π^perm_{=N} = 0 because L^perm_{N−1} is the whole space; same operator
--   - encoding: ⟨ψ|M_{E_PermInv}|ψ⟩ (a real number since M_{E_PermInv} is Hermitian) → the real part of expect; reason: for a Hermitian operator the expectation is real
--   - encoding: H ∈ S_N → parameters N, M (K) are naturals with 0 < N, 0 < M (0 < K); reason: the paper's N, M, K ≥ 1 (p. 25: "For all K, N, M ≥ 1")
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Lemma 5.14, p. 29

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Lemma 5.14 (arXiv:2609.37467v1, p. 29). There exists a universal constant `C_perm > 0` such
that, for every `T`-query adversary (online algorithm) for the permutation inversion game with
`H ∈ S_N` and every unit vector `|ψ⟩` on the purified-oracle and auxiliary registers,
`⟨ψ|M_{E_PermInv}|ψ⟩ ≤ min{1, C_perm (⟨ψ|Λ^perm|ψ⟩ + (T + 1)²)/N}`. Consequently, for every integer
`P ≥ 0`, `‖Π^perm_{≤P} M_{E_PermInv} Π^perm_{≤P}‖_op ≤ min{1, C_perm (P + (T + 1)²)/N}`. -/
theorem lemma_5_14 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N) (T : ℕ) (A : Type) [Fintype A] [DecidableEq A]
      (alg : OnlineAlg (permInv N hN).Pub T A), alg.WF →
      (∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
        (ψ : (Equiv.Perm (Fin N) × A) × Aux → ℂ), IsUnitVec ψ →
        (expect (tensorId Aux (purOp (permInv N hN) alg)) ψ).re ≤
          min 1 (C * ((expect (tensorId Aux (tensorId A (BaseModel.qrpm N hN).Lam)) ψ).re +
            ((T : ℝ) + 1) ^ 2) / N)) ∧
      (∀ P : ℕ, sizeNorm ((BaseModel.qrpm N hN).projLe P) (purOp (permInv N hN) alg) ≤
        min 1 (C * ((P : ℝ) + ((T : ℝ) + 1) ^ 2) / N)) := by sorry

end QAdvOpNorm
