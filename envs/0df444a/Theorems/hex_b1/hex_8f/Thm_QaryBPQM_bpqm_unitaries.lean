-- Prove2me | Theorems.hex_b1.hex_8f.Thm_QaryBPQM_bpqm_unitaries
-- name    : QaryBPQM.bpqm_unitaries
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:26.288723+00:00
-- url     : https://prove2.me/theorems/b18fada4-0abf-5639-a0a9-28de67d51f28
-- title:
--   Section III-A, Eqs. (2)–(3) — explicit BPQM check-node and bit-node unitaries
-- statement:
--   Let $q\ge2$ and work with the canonical states $\psi^{(i)}_u$ of Eq. (1) for admissible eigen lists $\lambda_1,\lambda_2$ (nonnegative, summing to $q$).
--
--   1. $\tilde U^{\boxplus}$ satisfies Eq. (2), $\tilde U^{\boxplus}(|v_j\rangle\otimes|v_{j'}\rangle)=|v_{j+j'}\rangle\otimes|v_{-j'}\rangle$, and both $\tilde U^\boxplus$ and the check-node unitary $U^{\boxplus}=(I\otimes F^\dagger)\,\mathrm{SWAP}\,\tilde U^{\boxplus}$ are unitary.
--   2. The channel-independent unitary $U^\boxplus$ turns the check-node combined channel into the heralded mixture of Lemma 12: for every $l$,
--   $$U^{\boxplus}[W_1\boxplus W_2](l)\,U^{\boxplus\dagger}=\sum_{m\in[q]}p^\boxplus_m\,|\psi^{(\boxplus,m)}_l\rangle\langle\psi^{(\boxplus,m)}_l|\otimes|m\rangle\langle m| ,$$
--   with $\psi^{(\boxplus,m)}$ the canonical states of $\lambda^\boxplus_m$.
--   3. $U_+(|v_j\rangle\otimes|v_{j'}\rangle)=|v_{j+j'}\rangle\otimes|v_{j'}\rangle$, and the bit-node unitary $U^{\circledast}_{\lambda_1,\lambda_2}=U^{\mathrm{control}}_{\lambda_1,\lambda_2}U_+$ is unitary and satisfies Eq. (3):
--   $$U^{\circledast}_{\lambda_1,\lambda_2}\big(|\psi^{(1)}_u\rangle\otimes|\psi^{(2)}_u\rangle\big)=|\psi^{\circledast}_u\rangle\otimes|0\rangle\qquad\forall u\in[q],$$
--   with $\psi^\circledast$ the canonical states of $\lambda^\circledast$ (Lemma 13).
--
--   These are the explicit unitaries a BPQM decoder applies at check and bit nodes.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: eigen lists λ1, λ2 of symmetric PSCs → admissible lists (λ_j ≥ 0, Σ_j λ_j = q); reason: by Lemmas 6–7 these are exactly the eigen lists of symmetric q-ary PSCs
--   - encoding: U^k_{λ1,λ2} when λ^⊛_k = 0 (then ζ̃_k = 0 and ζ_k = ζ̃_k/‖ζ̃_k‖ is undefined) → ζ_k := 0 (Lean's 0⁻¹ = 0), so U^k = I − 2|0⟩⟨0|, a unitary reflection; reason: boundary convention for an undefined case; the k-th term of U₊(ψ^{(1)}_u ⊗ ψ^{(2)}_u) is √λ^⊛_k(…) = 0, so Eq. (3) and unitarity are unaffected
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Section III-A, Eqs. (2)–(3) (PDF pp. 3–4); check-node conversion from the proof of Lemma 12 (Appendix E-A, PDF pp. 12–14)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Section III-A, Eqs. (2)–(3) (PDF pp. 3–4): the explicit BPQM unitaries on the
canonical states of Eq. (1).

1. `Ũ^⊞` satisfies Eq. (2), `Ũ^⊞(|v_j⟩ ⊗ |v_{j'}⟩) = |v_{j+j'}⟩ ⊗ |v_{−j'}⟩`, and `Ũ^⊞` and
   `U^⊞ = (I ⊗ F†) SWAP Ũ^⊞` are unitary.
2. The channel-independent check-node unitary converts the check-node combined channel into the
   heralded mixture of Lemma 12: for all admissible eigen lists `λ₁, λ₂` and every `l`,
   `U^⊞ [W₁ ⊞ W₂](l) U^⊞† = Σ_m p^⊞_m |ψ^{(⊞,m)}_l⟩⟨ψ^{(⊞,m)}_l| ⊗ |m⟩⟨m|`.
3. `U₊(|v_j⟩ ⊗ |v_{j'}⟩) = |v_{j+j'}⟩ ⊗ |v_{j'}⟩`, and for all admissible `λ₁, λ₂` the bit-node unitary
   `U^⊛_{λ₁,λ₂} = U^{control}_{λ₁,λ₂} U₊` is unitary and satisfies Eq. (3):
   `U^⊛_{λ₁,λ₂}(|ψ^{(1)}_u⟩ ⊗ |ψ^{(2)}_u⟩) = |ψ^⊛_u⟩ ⊗ |0⟩` for every `u`. -/
theorem bpqm_unitaries {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ j j' : ZMod q, matApply (UcheckTilde q) (tensorVec (fourierVec q j) (fourierVec q j')) =
      tensorVec (fourierVec q (j + j')) (fourierVec q (-j'))) ∧
    UcheckTilde q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ ∧
    Ucheck q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ ∧
    (∀ lam₁ lam₂ : ZMod q → ℝ, IsEigenListVec lam₁ → IsEigenListVec lam₂ → ∀ l : ZMod q,
      Ucheck q * checkComb (pureChan (canonState lam₁)) (pureChan (canonState lam₂)) l *
          (Ucheck q)ᴴ =
        heraldOut (checkWeight lam₁ lam₂) (fun m => canonState (checkEigen lam₁ lam₂ m)) l) ∧
    (∀ j j' : ZMod q, matApply (Uplus q) (tensorVec (fourierVec q j) (fourierVec q j')) =
      tensorVec (fourierVec q (j + j')) (fourierVec q j')) ∧
    (∀ lam₁ lam₂ : ZMod q → ℝ, IsEigenListVec lam₁ → IsEigenListVec lam₂ →
      Ubit lam₁ lam₂ ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ ∧
      ∀ u : ZMod q,
        matApply (Ubit lam₁ lam₂) (tensorVec (canonState lam₁ u) (canonState lam₂ u)) =
          tensorVec (canonState (bitEigen lam₁ lam₂) u) (ket0 q)) := by sorry

end QaryBPQM
