-- Prove2me | Theorems.hex_4e.hex_90.Thm_SelfTestG5_lemma_C_2
-- name    : SelfTestG5.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:38:24.982334+00:00
-- url     : https://prove2.me/theorems/4e9011ba-ffc0-5a98-abbe-b9bb997034be
-- title:
--   Lemma C.2 — $(U_A\otimes(-U_B)\otimes I_E)\phi=\eta/2$ and the four remaining binary differences are the off-diagonal unitary blocks
-- statement:
--   In the setting of Lemma C.1, for every identification satisfying the conclusion of Lemma C.1, there are unitaries $U_A:L_A\to K_A$ and $U_B:L_B\to K_B$ such that
--
--   $$(U_A\otimes(-U_B)\otimes I_E)\phi=\eta/2\quad\text{(C.10)},$$
--
--   and in the pair coordinates (Alice's pairs $\{2,3\}$ act on $e_0K_A\oplus L_A$ at question two and on $e_2K_A\oplus L_A$ at question three, Bob's on $hK_B\oplus L_B$ at question one and on $kK_B\oplus L_B$ at question two; each high component identified with its residual space, the low space fixed) Alice's two remaining binary differences $A_{23}-A_{22}$, $A_{33}-A_{32}$ are both $\begin{pmatrix}0&U_A\\U_A^\dagger&0\end{pmatrix}$ and Bob's $B_{13}-B_{12}$, $B_{23}-B_{22}$ are both $\begin{pmatrix}0&U_B\\U_B^\dagger&0\end{pmatrix}$.
--
--   Differences from the source:
--   - reading: Lemma C.2 in the coordinates fixed in the proof of Lemma C.1 → for every $K_X,L_X,C_X,\eta,\phi$ satisfying the conclusion of Lemma C.1; reason: the conclusion of C.1 (equal $\eta$ on the four diagonal components, coordinate projections, Alice's Table 1 effects, faithful supports) fixes the frames up to $I_4\otimes Y_X$ on the high spaces and arbitrary unitaries on $L_X$, under which (C.10) and the block forms are covariant; the proof ((C.9), (C.11), (4.4)–(4.7)) uses only that conclusion
--   - reading: the differences in the pair coordinates → $C_X(\text{difference})C_X^\dagger=P^\dagger\begin{pmatrix}0&U\\U^\dagger&0\end{pmatrix}P$ with $P$ the pair coordinates (so the difference is supported on its pair space); reason: the proof's first sentence places each pair on that pair space ((C.2), (C.9)); the pair coordinates only describe operators there
--   - encoding: finite-dimensional strategy $(\rho, M, N)$ on Hilbert spaces $H_A$, $H_B$ → a `QuantumParallelRepetition.Strategy G5`: arbitrary finite index types, density matrix, one POVM per question; $p=\mathrm{Re}\,\mathrm{Tr}[\rho(M\otimes N)]$; reason: every finite-dimensional Hilbert space is $\mathbb C^n$; the trace is real for positive operators
--   - encoding: $K_A$, $K_B$, $H_E$ finite-dimensional Hilbert spaces → $K_X=\mathbb C^{k_X}$, $H_E$ any finite index type; a purification is $\Omega$ with $\mathrm{Tr}_E|\Omega\rangle\langle\Omega|=\rho$; reason: finite-dimensional spaces up to isometry
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma C.2, p. 27

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
import Definitions.hex_46.hex_47.Def_SelfTestG5_Support

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma C.2** (arXiv:2609.24349v1, p. 27), for every identification satisfying the conclusion
of Lemma C.1. In the setting of Lemma C.1, there are unitaries `U_A : L_A → K_A`, `U_B : L_B → K_B`
with `(U_A ⊗ (−U_B) ⊗ I_E)ϕ = η/2` (C.10), and in the pair coordinates (Alice's pairs `{2, 3}` act on
`e₀K_A ⊕ L_A` at question two and `e₂K_A ⊕ L_A` at question three, Bob's on `hK_B ⊕ L_B` at question
one and `kK_B ⊕ L_B` at question two; each high component identified with its residual space, the
low space fixed) Alice's two remaining binary differences `A23 − A22`, `A33 − A32` are both
`[[0, U_A], [U_A†, 0]]` and Bob's `B13 − B12`, `B23 − B22` are both `[[0, U_B], [U_B†, 0]]`
(each supported on its pair space). -/
theorem lemma_C_2 (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω) (sA : Matrix S.Alice S.Alice ℂ)
    (sB : Matrix S.Bob S.Bob ℂ) (hsA : IsSupportProj sA (reducedA S.state.matrix))
    (hsB : IsSupportProj sB (reducedB S.state.matrix)) :
    ∀ (kA lA kB lB : ℕ) (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) S.Alice ℂ)
      (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) S.Bob ℂ)
      (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ),
      IsC1Identification (fun x a => sA * (S.aliceMeasurement x).effect a * sA)
        (fun y b => sB * (S.bobMeasurement y).effect b * sB) sA sB Ω CA CB η ϕ →
      ∃ (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ),
        UA * UAᴴ = 1 ∧ UAᴴ * UA = 1 ∧ UB * UBᴴ = 1 ∧ UBᴴ * UB = 1 ∧
        ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η ∧
        CA * (sA * ((S.aliceMeasurement 2).effect 3 - (S.aliceMeasurement 2).effect 2) * sA) *
            CAᴴ = (pairCoord (k := kA) (l := lA) (e4 0))ᴴ * swapBlock UA * pairCoord (k := kA) (l := lA) (e4 0) ∧
        CA * (sA * ((S.aliceMeasurement 3).effect 3 - (S.aliceMeasurement 3).effect 2) * sA) *
            CAᴴ = (pairCoord (k := kA) (l := lA) (e4 2))ᴴ * swapBlock UA * pairCoord (k := kA) (l := lA) (e4 2) ∧
        CB * (sB * ((S.bobMeasurement 1).effect 3 - (S.bobMeasurement 1).effect 2) * sB) *
            CBᴴ = (pairCoord (k := kB) (l := lB) hv)ᴴ * swapBlock UB * pairCoord (k := kB) (l := lB) hv ∧
        CB * (sB * ((S.bobMeasurement 2).effect 3 - (S.bobMeasurement 2).effect 2) * sB) *
            CBᴴ = (pairCoord (k := kB) (l := lB) kv)ᴴ * swapBlock UB * pairCoord (k := kB) (l := lB) kv := by sorry

end SelfTestG5
