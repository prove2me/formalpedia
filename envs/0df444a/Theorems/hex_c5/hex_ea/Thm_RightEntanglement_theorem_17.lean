-- Prove2me | Theorems.hex_c5.hex_ea.Thm_RightEntanglement_theorem_17
-- name    : RightEntanglement.theorem_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:41.034913+00:00
-- url     : https://prove2.me/theorems/c5eaf2f4-f278-52f5-93c6-b20d8f99f953
-- title:
--   Theorem 17 — exact state self-test of $|\psi_c\rangle$ by the flagged game of a suitable base game
-- statement:
--   Let $G$ (nonempty finite question and answer sets, full-support distribution) be suitable at $c$, and let $G_{\mathrm{flag}}$ be the flagged game with any full-support question distribution. Every finite-dimensional perfect strategy for $G_{\mathrm{flag}}$ with a pure shared state $|\Psi\rangle$ admits unitary identifications $V_A$, $V_B$ of its Schmidt supports with $H_c\otimes J$, for a finite-dimensional $J$, such that
--   $$(V_A\otimes V_B)|\Psi\rangle=|\psi_c\rangle\otimes|\mathrm{aux}\rangle$$
--   for a unit vector $|\mathrm{aux}\rangle\in J\otimes J$, where $|\psi_c\rangle=(c|\perp,\perp\rangle+\sum_{j=1}^d|j,j\rangle)/\sqrt{c^2+d}$ (59).
--
--   Differences from the source:
--   - encoding: finite-dimensional tensor-product strategies with a shared state → strategies `Strategy (Fin dA) (Fin dB)` with a pure shared unit vector ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}; reason: a mixed state is purified with a finite ancilla on one side, which changes no correlation; same values and same perfect strategies
--   - encoding: G_flag answer sets {⊥} ⊔ A on base questions, {±1} ⊔ (B ∖ {b_x}) on T_x, {±1} ⊔ (A ∖ {a_y}) on U_y → fixed answer types `Option A ⊕ (ℤˣ ⊕ B)` (Alice) and `Option B ⊕ (ℤˣ ⊕ A)` (Bob); an answer outside the question's answer set always loses; reason: the paper's own convention for fixed answer sets in Appendix C ("adding answers that always lose", p. 23); a perfect strategy gives such answers zero weight on the Schmidt supports, and moving their weight to a valid answer never lowers the winning probability, so values and perfect strategies are unchanged
--   - encoding: "Use any full-support distribution on the enlarged question product" → the statement is quantified over every π' with `(flagGame G D π').Valid` (full support, total mass 1); reason: same instances
--   - reading: (i) G is a pseudo-telepathy game that exactly self-tests a value-one projective strategy (|Φ_d⟩, P, Q), for every finite-dimensional perfect strategy with a pure shared state, state and measurements on the Schmidt supports up to local isometries and an auxiliary factor → `Suitable`: (Φ_d, P, conj Q) is projective and wins with probability one, and every finite-dimensional perfect strategy satisfies `SelfTest` (unitary identifications of the Schmidt supports with ℂ^d ⊗ J intertwining the compressed effects with P ⊗ I_J and conj Q ⊗ I_J, and Ψ ↦ Φ_d ⊗ aux); reason: the weakest standard reading of an exact self-test, which makes the theorem strongest; 'pseudo-telepathy' (ω* = 1, no classical perfect strategy) follows from the other clauses: (58) with c < 1 forces d ≥ 2, so every perfect strategy has Schmidt rank ≥ 2
--   - reading: Q^r_b in condition (ii) and in the tracial hypothesis → Bob's canonical effects in the unconjugated picture: Bob physically measures conj(Q^r_b) (in `winProbOf` and `SelfTest`), and `TracialRigid` uses Q^r_b; reason: p. 24: 'w Bob's unconjugated directions, as in (2)'; in tracial form p = τ(E F) Bob's effects are transposed (Section 2.1), and conj(Q)ᵀ = Q for Hermitian Q
--   - encoding: unitary identifications V_A : H^0_A ≅ H ⊗ J, V_B : H^0_B ≅ H ⊗ J of the Schmidt supports, J finite-dimensional, effects compressed to the supports → matrices W_A, W_B with W W† = 1 and W†W the support projection of the reduced state ρ_A, resp. ρ_B (`IsSupportUnitary`), J = ℂ^m, and W A W† in place of V_A (Π A Π) V_A*; reason: W = V ∘ Π for the unitary V of the support and the orthogonal projection Π onto it; the same data
--   - encoding: (V_A ⊗ V_B)|Ψ⟩ = |φ⟩ ⊗ |aux⟩ up to the canonical regrouping of tensor factors → ((W_A ⊗ W_B)Ψ)_{(h,k),(h',k')} = φ_{h,h'} · aux_{k,k'} with aux a unit vector of ℂ^m ⊗ ℂ^m; reason: coordinate form of the regrouping (H⊗J)⊗(H⊗J) ≅ (H⊗H)⊗(J⊗J)
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Theorem 17, p. 24

import Definitions.hex_84.hex_ea.Def_RightEntanglement_Flag

namespace RightEntanglement

/-- Theorem 17 (exact state self-test), arXiv:2610.06512v1, p. 24. Let `G` be suitable at `c`
(data `D`), and let `G_flag` be the flagged game with any full-support question distribution
`π'`. Every finite-dimensional perfect strategy for `G_flag` with a pure shared state `|Ψ⟩` admits
unitary identifications `V_A`, `V_B` of its Schmidt supports with `H_c ⊗ J`, `J` finite-dimensional,
such that `(V_A ⊗ V_B)|Ψ⟩ = |ψ_c⟩ ⊗ |aux⟩` for a unit vector `|aux⟩ ∈ J ⊗ J`. -/
theorem theorem_17 {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (hG : G.Valid) (D : FlagData X Y A B) (c : ℝ) (hsuit : Suitable G D c)
    (π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ) (hπ' : (flagGame G D π').Valid) (dA dB : ℕ)
    (S : Strategy (Fin dA) (Fin dB) (X ⊕ Fin 2) (Y ⊕ Fin 2) (Option A ⊕ (ℤˣ ⊕ B))
      (Option B ⊕ (ℤˣ ⊕ A)))
    (hS : winProb (flagGame G D π') S = 1) :
    StateSelfTest S (psiC D.d c) := by sorry

end RightEntanglement
