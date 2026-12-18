-- Prove2me | Theorems.hex_a3.hex_36.Thm_WitnessExpansion_lemma_5
-- name    : WitnessExpansion.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:07.485622+00:00
-- url     : https://prove2.me/theorems/a3362c43-837e-5040-8166-fe2ee5930d5b
-- title:
--   Lemma 5 — simplification for permutation-invariant operators
-- statement:
--   For every operator $B$ on $(\mathbb C^d)^{\otimes4}$ commuting with all $P^{(4)}_\omega$, $\omega\in S_4$ (E23), and every $\lambda\vdash4$ with $\ell(\lambda)\le d$: $\frac{d_\lambda}{24}\sum_{\omega\in S_4}\mathrm{Tr}(BP^{(4)}_{\omega^{-1}})P^{(4)}_\omega P_\lambda=\frac1{d_\lambda}\mathrm{Tr}(BP_\lambda)P_\lambda$ (E24).
--
--   Differences from the source:
--   - encoding: (C^d)^{⊗4}, P^{(4)}_π, p_λ, q_λ, p̂_λ, q̂_λ, χ_λ, d_λ, D^±_λ → Fin 4 → Qubits n, permOp, pMom, qMom, pHat, qHat (character sums (E16)), chi (Table II), spechtDim, dPlus, dMinus (Table I); reason: the paper's definitions; π is any permutation of cycle type λ
--   - encoding: C^d → an arbitrary finite basis type D with d = card D; reason: relabelling
-- source:
--   arXiv:2606.27105v1, Lemma 5, p. 40

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Lemma 5** (simplification for permutation-invariant operators), arXiv:2606.27105v1, p. 40.
For every operator `B` on `(ℂ^d)^{⊗4}` with `[B, P^{(4)}_ω] = 0` for all `ω ∈ S_4` (E23) and every
partition `λ ⊢ 4` with `ℓ(λ) ≤ d`,
`(d_λ/24) Σ_{ω∈S_4} Tr(B P^{(4)}_{ω⁻¹}) P^{(4)}_ω P_λ = (1/d_λ) Tr(B P_λ) P_λ` (E24). -/
theorem lemma_5 {D : Type} [Fintype D] [DecidableEq D]
    (B : Matrix (Fin 4 → D) (Fin 4 → D) ℂ) (hB : ∀ ω : Equiv.Perm (Fin 4), B * permOp (D := D) ω = permOp (D := D) ω * B)
    (lam : Part4) (hlam : lam.len ≤ Fintype.card D) :
    ((spechtDim lam : ℂ) / 24) • ∑ ω : Equiv.Perm (Fin 4),
        (B * permOp (D := D) ω⁻¹).trace • (permOp (D := D) ω * youngProj lam) =
      ((spechtDim lam : ℂ))⁻¹ • ((B * youngProj lam).trace • youngProj lam) := by sorry

end WitnessExpansion
