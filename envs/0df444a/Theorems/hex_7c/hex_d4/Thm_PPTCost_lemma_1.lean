-- Prove2me | Theorems.hex_7c.hex_d4.Thm_PPTCost_lemma_1
-- name    : PPTCost.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:47:08.343982+00:00
-- url     : https://prove2.me/theorems/7cd42df6-917c-5a2f-af6f-6b22be5f18b5
-- title:
--   Lemma 1 — every bosonic Gaussian state has positive semidefinite bi-negativity
-- statement:
--   Let $\rho$ be a Gaussian state of finitely many bosonic modes, split into the modes $A$ of the first party and the modes $B$ of the second (any first moments, mixed or pure). Let $\rho^\Gamma$ be its partial transpose on $B$ in the Fock basis. Then $\rho^\Gamma$ is the kernel of a bounded self-adjoint operator $T$ on $\ell^2(\mathbb N^{A\sqcup B})$, its modulus $|\rho^\Gamma|=|T|=(T^*T)^{1/2}$ is trace class, and the bi-negativity is positive semidefinite:
--   $$|\rho^\Gamma|^\Gamma\ \ge\ 0.$$
--
--   Differences from the source:
--   - reading: |ρ^Γ|^Γ ≥ 0 → ρ^Γ is the kernel of a bounded self-adjoint operator T on ℓ²(ℕ^{A⊔B}), |T| is trace class, and the partial transpose of the kernel of |T| is a positive semidefinite kernel; reason: in infinite dimensions |ρ^Γ| is defined through the operator ρ^Γ; the paper uses ‖ρ^Γ‖₁ < ∞ in the proof (|ρ^Γ|/‖ρ^Γ‖₁)
--   - generalization: a bi-partite system with a finite number of canonical degrees of freedom → any finite sets of modes A and B, either possibly empty; reason: the paper's systems are the cases with both parties nonempty
--   - encoding: partial transposition (phase-space mirror P on one party) → transpose of B's modes in the Fock basis; reason: the Fock-basis transpose is the mirror p ↦ −p on B's modes; another basis changes it by a local unitary, which preserves positivity
--   - encoding: Gaussian state with covariance matrix Γ (Ref. [15]) → published GaussianAt with interleaved quadratures and vacuum covariance 𝟙; reason: same convention as Ref. [15]
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, Lemma 1, p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_75.hex_ce.Def_PPTCost_Gaussian

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace PPTCost

/-- **Lemma 1 (arXiv:quant-ph/0207146v1, p. 3).** Let `ρ` be a Gaussian state of finitely many
bosonic modes, split into the modes `A` of the first party and `B` of the second. Then the
partial transpose `ρ^Γ` (on `B`, in the Fock basis) is the kernel of a bounded self-adjoint
operator `T` on `ℓ²(ℕ^{A ⊕ B})`, its modulus `|ρ^Γ| = |T| = (T*T)^{1/2}` is trace class, and the
bi-negativity `|ρ^Γ|^Γ` is positive semidefinite. -/
theorem lemma_1 {A B : Type} [Fintype A] [Fintype B]
    (rho : State (Occupation (A ⊕ B))) (hG : IsGaussianState rho) :
    ∃ T : FockSpace (A ⊕ B) →L[ℂ] FockSpace (A ⊕ B),
      kernelOf T = fockPartialTransposeB rho.coefficients ∧ IsSelfAdjoint T ∧
        IsTraceClass (kernelOf (operatorAbs T)) ∧
          KernelPosSemidef (fockPartialTransposeB (kernelOf (operatorAbs T))) := by sorry

end PPTCost
