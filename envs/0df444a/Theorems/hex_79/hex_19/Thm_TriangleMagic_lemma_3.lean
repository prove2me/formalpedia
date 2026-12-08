-- Prove2me | Theorems.hex_79.hex_19.Thm_TriangleMagic_lemma_3
-- name    : TriangleMagic.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:20.325088+00:00
-- url     : https://prove2.me/theorems/7919120e-acfd-52e6-adb3-687f18cb589c
-- title:
--   Lemma 3: the Triangle Criterion detects $\rho$ iff $\mathrm{Tr}(W_U\rho)<0$ for some Clifford unitary $U$
-- statement:
--   **Lemma 3.** Let $n\ge1$ and $\rho$ an $n$-qubit state. Then $\rho$ is detected by the Triangle Criterion if and only if there is a Clifford unitary $U$ with $\mathrm{Tr}(W_U\rho)<0$, where
--   $$W_U=U\Big(\big(|+\rangle\langle+|+|{+i}\rangle\langle{+i}|-|0\rangle\langle0|\big)\otimes|0^{n-1}\rangle\langle0^{n-1}|\Big)U^\dagger.\qquad(B1)$$
--
--   Differences from the source:
--   - encoding: the tensor factor order in (B1) → the single-qubit factor acts on the first qubit (index 0) and $|0^{n-1}\rangle$ on the others; reason: a fixed qubit ordering; any other position differs by a qubit permutation, which is Clifford
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Lemma 3, p. 10

import Mathlib
import Definitions.hex_8e.hex_8b.Def_TriangleMagic_TriangleCriterion

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Lemma 3** (arXiv:2512.16777v2, p. 10). An `n`-qubit state `ρ` is detected by the Triangle
Criterion if and only if `Tr(W_U ρ) < 0` for some Clifford unitary `U`, where
`W_U = U((|+⟩⟨+| + |+i⟩⟨+i| − |0⟩⟨0|) ⊗ |0^{n−1}⟩⟨0^{n−1}|)U†` (Eq. (B1)). -/
theorem lemma_3 {n : ℕ} [NeZero n] (ρ : Mat n) (hρ : IsDensity ρ) :
    TriangleDetected ρ ↔ ∃ U : Mat n, IsClifford U ∧ ovl (witnessU U) ρ < 0 := by sorry

end TriangleMagic
