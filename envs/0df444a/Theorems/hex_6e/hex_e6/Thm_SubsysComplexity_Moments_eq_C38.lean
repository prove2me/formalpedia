-- Prove2me | Theorems.hex_6e.hex_e6.Thm_SubsysComplexity_Moments_eq_C38
-- name    : SubsysComplexity.Moments.eq_C38
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:31.468668+00:00
-- url     : https://prove2.me/theorems/6ee624ad-cc08-5ff6-af64-7a9d36df5cca
-- title:
--   Eq. (C.38) — exact Haar moments of the overlap $\operatorname{tr}(\rho\sigma)$
-- statement:
--   Let $U$ be Haar-random on $U(D)$, $D=D_AD_B$, let $|\psi\rangle\in\mathbb C^{D_A}\otimes\mathbb C^{D_B}$ be a fixed unit vector, $\rho=\operatorname{tr}_B(U|\psi\rangle\langle\psi|U^\dagger)$, and let $\sigma$ be a fixed density matrix on $A$. For every $k\in\mathbb N$,
--   $$\mathbb E_{\mu_H}\big[(\operatorname{tr}\rho\sigma)^k\big]=\frac{1}{\prod_{i=1}^{k}(D+k-i)}\sum_{\pi\in S_k}D_B^{\ell(\pi)}\prod_{i=1}^{\ell(\pi)}\operatorname{tr}\big(\sigma^{\lambda_i(\pi)}\big),$$
--   where $\lambda(\pi)=(\lambda_1,\dots,\lambda_{\ell(\pi)})\vdash k$ is the cycle type of $\pi$, fixed points included, and $\ell(\pi)$ its number of cycles.
--
--   This is the exact Haar value of the moments; Eq. (C.39) bounds it and Proposition 1 transfers the bound to approximate designs.
--
--   Differences from the source:
--   - generalization: qubit subsystems: D_A = 2^{n_A}, D_B = 2^{n_B} (q = 2), A a subset of the n qubits → arbitrary finite bases ιA, ιB with D_A = card ιA, D_B = card ιB and the whole system indexed by ιA × ιB; reason: only the tensor structure C^D = C^{D_A} ⊗ C^{D_B} is used; the qubit case is ιA = (Fin n_A → Fin 2), ιB = (Fin n_B → Fin 2) after a fixed relabelling of qubits
--   - encoding: tr(ρσ) → the real part (ρσ).trace.re; reason: tr(ρσ) is real for Hermitian ρ, σ; same values
--   - encoding: ∏_i tr(σ^{λ_i(π)}) → product over the multiset λ(π) of the real parts (σ^m).trace.re; reason: each tr(σ^m) is real for Hermitian σ; same values
-- source:
--   Y. Fan, N. Hunter-Jones, A. Karch, S. Mittal, Sharp Transitions for Subsystem Complexity, arXiv:2510.18832v2, p. 44, Eq. (C.38) (with (C.34)-(C.37))

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States

noncomputable section

namespace SubsysComplexity.Moments

open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped Matrix ComplexOrder

/-- **Eq. (C.38)** (arXiv:2510.18832v2, p. 44): exact Haar moments of the overlap. For `U` Haar
random on `U(D)`, `D = D_A D_B`, a fixed unit vector `|ψ⟩` on `A ⊗ B`, `ρ = tr_B(U|ψ⟩⟨ψ|U†)` and
a fixed state `σ` on `A`,
`E_{µ_H}[(tr ρσ)^k] = (∏_{i=1}^k (D + k − i))⁻¹ Σ_{π ∈ S_k} D_B^{ℓ(π)} ∏_{i=1}^{ℓ(π)} tr(σ^{λ_i(π)})`,
with `λ(π)` the cycle type of `π` including fixed points and `ℓ(π)` its number of parts. -/
theorem eq_C38 {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂(haarU (ιA × ιB)) =
      (∑ π : Equiv.Perm (Fin k),
          (Fintype.card ιB : ℝ) ^ numCycles π *
            ((cycleParts π).map (fun m => (σ ^ m).trace.re)).prod) /
        ∏ i ∈ Finset.Icc 1 k, ((Fintype.card ιA * Fintype.card ιB : ℕ) + k - i : ℝ) := by sorry

end SubsysComplexity.Moments
