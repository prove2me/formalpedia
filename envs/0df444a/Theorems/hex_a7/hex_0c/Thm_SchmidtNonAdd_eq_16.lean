-- Prove2me | Theorems.hex_a7.hex_0c.Thm_SchmidtNonAdd_eq_16
-- name    : SchmidtNonAdd.eq_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:06.994415+00:00
-- url     : https://prove2.me/theorems/a70c4caa-2032-5364-ae9e-c47a758feb2a
-- title:
--   Eq. (16) — $r_c(\psi)\ge\|\psi\|_{\ell_1}+1$ for pure states, with equality for maximally coherent $\psi$
-- statement:
--   Let $\psi\in\mathbb C^d$ be a unit vector. Then
--   $$r_c(\psi)\ge\|\,|\psi\rangle\langle\psi|\,\|_{\ell_1}+1,$$
--   where $r_c(\psi)$ is the number of nonzero coordinates of $\psi$ and $\|\rho\|_{\ell_1}=\sum_{i\neq j}|\rho_{ij}|$. Equality holds whenever all nonzero coordinates of $\psi$ have the same modulus (in particular for the maximally coherent state $|\varphi_m\rangle$, up to a permutation of the basis and phases).
--
--   Differences from the source:
--   - generalization: equality whenever |ψ⟩ is maximally coherent → equality whenever all nonzero amplitudes of ψ have the same modulus; reason: this class contains the maximally coherent states |φ_m⟩ (and their basis permutations and phases), so the source's equality case is a special case
--   - encoding: pure state |ψ⟩ and ||ψ||_ℓ1 → unit vector ψ : Fin d → ℂ (Σ|ψ_i|² = 1) and l1Norm of |ψ⟩⟨ψ|; reason: the ℓ1 norm of a pure state is that of its density matrix
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Eq. (16) (p. 4), p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Eq. (16) (p. 4): for every pure state `ψ ∈ ℂ^d`,
`r_c(ψ) ≥ ‖ψ‖_ℓ1 + 1`, with equality whenever all nonzero amplitudes of `ψ` have the same
modulus (in particular for the maximally coherent states, up to permutation and phases). -/
theorem eq_16 (d : ℕ) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    (coherenceRankVec ψ : ℝ) ≥ l1Norm (proj ψ) + 1 ∧
      ((∀ i j, ψ i ≠ 0 → ψ j ≠ 0 → ‖ψ i‖ = ‖ψ j‖) →
        (coherenceRankVec ψ : ℝ) = l1Norm (proj ψ) + 1) := by sorry

end SchmidtNonAdd
