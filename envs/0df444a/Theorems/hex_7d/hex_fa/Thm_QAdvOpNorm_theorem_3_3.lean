-- Prove2me | Theorems.hex_7d.hex_fa.Thm_QAdvOpNorm_theorem_3_3
-- name    : QAdvOpNorm.theorem_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:25.00933+00:00
-- url     : https://prove2.me/theorems/7dfab4e6-d125-50a5-8422-73adf6ac7373
-- title:
--   Theorem 3.3: the game operator E^H is Hermitian with norm ≤ 1 (0 ⪯ E^H ⪯ I for search) and gives the QAI and bit-fixing advantages
-- statement:
--   Fix a game $G$ and the online algorithm $A$ used after the challenge is generated. The game-operator family $E=\{E^H\}$ on register $A$ induced by $(G,A)$ — $E^H=(I_A\otimes\langle0|_W)(V^H)^\dagger\Pi V^H(I_A\otimes|0\rangle_W)$ for a search game and $\frac12(E^H_T-E^H_F)$ for a decision game — satisfies: every $E^H$ is Hermitian with $\|E^H\|_{op}\le1$, and $0\preceq E^H\preceq I$ if $G$ is a search game. With $M_E=\sum_H|H\rangle\langle H|_O\otimes E^H$: a quantum auxiliary-input adversary using $A$ with advice family $\{\rho_H\}$ has advantage $|\mathbb E_H[\mathrm{Tr}(\rho_HE^H)]|$, and a bit-fixing adversary whose online algorithm is $A$ and whose offline phase produces $|\psi_0\rangle_{OAZB}$ has advantage $|\langle\psi_0|(M_E\otimes I_{ZB})|\psi_0\rangle|$.
--
--   Differences from the source:
--   - generalization: there exists a game-operator family E induced by (G, A) → the explicit family gameOp G alg (the construction of the proof, p. 15); reason: exhibiting the proof's E proves the existential; the statement specializes to the printed one
--   - generalization: a game in the QROM or QRPM (§3.1) → a game over any oracle space (OracleSpace), including the QROM, QRPM and salted spaces; reason: the theorem and its proof do not use the oracle distribution; the QROM and QRPM are instances
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: the advantage of the QAI adversary / of the bit-fixing adversary → advOf G.kind of winQAI (resp. winBF), the winning probability computed by running the purified experiment; the advice ρ_H any density matrices on A; the offline phase any well-formed Offline with positive postselection probability; reason: operational definitions of §3.2; the theorem relates them to E^H
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Theorem 3.3, p. 15

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Theorem 3.3 (arXiv:2609.37467v1, p. 15). Fix a game `G = (C)` and the online algorithm `A`
used after the challenge is generated. The game-operator family `E = {E^H}` on register `A`
induced by `(G, A)` (`gameOp`, the construction of the proof) has every `E^H` Hermitian with
`‖E^H‖_op ≤ 1`, and `0 ⪯ E^H ⪯ I` if `G` is a search game. With `M_E = Σ_H |H⟩⟨H|_O ⊗ E^H`:
a quantum auxiliary-input adversary using `A` with advice family `{ρ_H}` has advantage
`|E_H[Tr(ρ_H E^H)]|`, and a bit-fixing adversary whose online algorithm is `A` and whose offline
phase produces `|ψ_0⟩_{OAZB}` has advantage `|⟨ψ_0|(M_E ⊗ I_{ZB})|ψ_0⟩|`. -/
theorem theorem_3_3 (Ω : OracleSpace) (G : Game Ω) (hG : G.WF) (T : ℕ) (A : Type) [Fintype A]
    [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    (∀ H, (gameOp G alg H).IsHermitian ∧ opNorm (gameOp G alg H) ≤ 1) ∧
    (G.kind = .search → ∀ H, (gameOp G alg H).PosSemidef ∧ (1 - gameOp G alg H).PosSemidef) ∧
    (∀ ρ : Ω.F → Matrix A A ℂ, (∀ H, IsDensity (ρ H)) →
      advOf G.kind (winQAI G alg ρ) =
        ‖(1 / (Fintype.card Ω.F : ℂ)) * ∑ H, Matrix.trace (ρ H * gameOp G alg H)‖) ∧
    (∀ (P : ℕ) (off : Offline Ω A P), off.WF → 0 < off.postProb →
      advOf G.kind (winBF G alg off) =
        ‖expect (tensorId (off.Z × Bool) (purOp G alg)) off.postState‖) := by sorry

end QAdvOpNorm
