-- Prove2me | Theorems.hex_8f.hex_d9.Thm_RightEntanglement_theorem_11
-- name    : RightEntanglement.theorem_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:39.42852+00:00
-- url     : https://prove2.me/theorems/8fd9628b-e4c7-57a7-bb6d-d5918c15fcf2
-- title:
--   Theorem 11 — exact self-test of the state (12) and the measurements of Section 3.2 by $G_{\mathrm{FMS}}$
-- statement:
--   Let $(|\Psi\rangle,\{A^q_a\},\{B^r_b\})$ be a finite-dimensional perfect strategy for $G_{\mathrm{FMS}}$ with a pure shared state, and let $H^0_A$, $H^0_B$ be the Schmidt supports of $|\Psi\rangle$. Then there exist a finite-dimensional Hilbert space $J$, a unit vector $|\mathrm{aux}\rangle\in J\otimes J$ and unitary identifications $V_A:H^0_A\cong H\otimes J$, $V_B:H^0_B\cong H\otimes J$ ($H=\mathbb C|\perp\rangle\oplus\mathbb C^2\otimes\mathbb C^2$) such that
--   $$(V_A\otimes V_B)|\Psi\rangle=|\psi\rangle\otimes|\mathrm{aux}\rangle\qquad(38)$$
--   up to the canonical regrouping of tensor factors, where $|\psi\rangle$ is the state (12). Moreover, after compressing all measurement effects to the Schmidt supports,
--   $$V_AA^q_aV_A^*=M^q_a\otimes I_J,\qquad V_BB^r_bV_B^*=\overline{N^r_b}\otimes I_J\qquad(39)$$
--   for every question and answer, the conjugate taken entrywise in the basis $(|\perp\rangle,|00\rangle,|01\rangle,|10\rangle,|11\rangle)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional tensor-product strategies with a shared state → strategies `Strategy (Fin dA) (Fin dB)` with a pure shared unit vector ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}; reason: a mixed state is purified with a finite ancilla on one side, which changes no correlation; same values and same perfect strategies
--   - encoding: five answers per question of G_FMS, with question-dependent meaning → answer type `Fin 5` for both players with the fixed per-question labelling `decA`, `decB` (⊥ or a sign first, then the Magic-Square answers in a fixed order); reason: a relabelling of each question's five answers; the same game
--   - encoding: unitary identifications V_A : H^0_A ≅ H ⊗ J, V_B : H^0_B ≅ H ⊗ J of the Schmidt supports, J finite-dimensional, effects compressed to the supports → matrices W_A, W_B with W W† = 1 and W†W the support projection of the reduced state ρ_A, resp. ρ_B (`IsSupportUnitary`), J = ℂ^m, and W A W† in place of V_A (Π A Π) V_A*; reason: W = V ∘ Π for the unitary V of the support and the orthogonal projection Π onto it; the same data
--   - encoding: (V_A ⊗ V_B)|Ψ⟩ = |φ⟩ ⊗ |aux⟩ up to the canonical regrouping of tensor factors → ((W_A ⊗ W_B)Ψ)_{(h,k),(h',k')} = φ_{h,h'} · aux_{k,k'} with aux a unit vector of ℂ^m ⊗ ℂ^m; reason: coordinate form of the regrouping (H⊗J)⊗(H⊗J) ≅ (H⊗H)⊗(J⊗J)
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Theorem 11, p. 19

import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS
import Definitions.hex_50.hex_5e.Def_RightEntanglement_SelfTest

namespace RightEntanglement

/-- Theorem 11 (exact self-test), arXiv:2610.06512v1, p. 19. Let `(|Ψ⟩, {A^q_a}, {B^r_b})` be a
finite-dimensional perfect strategy for `G_FMS` with a pure shared state, with Schmidt supports
`H^0_A`, `H^0_B`. Then there are a finite-dimensional Hilbert space `J`, a unit vector
`|aux⟩ ∈ J ⊗ J` and unitary identifications `V_A : H^0_A ≅ H ⊗ J`, `V_B : H^0_B ≅ H ⊗ J` with
`(V_A ⊗ V_B)|Ψ⟩ = |ψ⟩ ⊗ |aux⟩` (38), `|ψ⟩` the state (12), and, after compressing all effects to the
Schmidt supports, `V_A A^q_a V_A* = M^q_a ⊗ I_J` and `V_B B^r_b V_B* = conj(N^r_b) ⊗ I_J` (39) for
every question and answer. -/
theorem theorem_11 (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) QA QB (Fin 5) (Fin 5))
    (hS : winProb gFMS S = 1) :
    SelfTest S psiFMS idealM (fun r b => conjEff (idealN r b)) := by sorry

end RightEntanglement
