-- Prove2me | Theorems.hex_97.hex_67.Thm_MFInterchange_lemma_G_3
-- name    : MFInterchange.lemma_G_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:11.034334+00:00
-- url     : https://prove2.me/theorems/976794e1-cd4c-58d7-865d-e76f1a60890c
-- title:
--   Lemma G.3 — $\Gamma_\beta(A_1),\Gamma_\beta(A_2)\le\Gamma\Rightarrow\|[A_1A_2,O]\|_\rho^2\le2\Gamma^2(\|[A_1,O]\|_\rho^2+\|[A_2,O]\|_\rho^2)$
-- statement:
--   Let $H$ be a Hermitian matrix on a finite-dimensional space, $\beta>0$, $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$ and $\Gamma_\beta(A)=\max\{\|\rho^{-1/4}A\rho^{1/4}\|,\|\rho^{1/4}A\rho^{-1/4}\|\}$ (operator norms) (G.16). For all $A_1,A_2,O$ and $\Gamma\in\mathbb R$ with $\Gamma_\beta(A_1)\le\Gamma$ and $\Gamma_\beta(A_2)\le\Gamma$: $\|[A_1A_2,O]\|_\rho^2\le2\Gamma^2(\|[A_1,O]\|_\rho^2+\|[A_2,O]\|_\rho^2)$, $\|\cdot\|_\rho$ the KMS norm.
--
--   Differences from the source:
--   - generalization: ρ the Gibbs state of the interchange Hamiltonian on (C^d)^{⊗n} → ρ the Gibbs state of an arbitrary Hermitian H on an arbitrary finite-dimensional space; reason: the proof uses only (G.19), valid for any Gibbs state; H = interchange Hamiltonian gives the source statement
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma G.3, p. 45

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma G.3** (arXiv:2610.01987v2, p. 45). If `Γ_β(A₁), Γ_β(A₂) ≤ Γ`, then
`‖[A₁A₂, O]‖²_ρ ≤ 2Γ² (‖[A₁, O]‖²_ρ + ‖[A₂, O]‖²_ρ)` (Gibbs state of any Hermitian `H`). -/
theorem lemma_G_3 {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (A₁ A₂ O : Matrix ι ι ℂ) (Γ : ℝ) (h₁ : modNorm β H A₁ ≤ Γ)
    (h₂ : modNorm β H A₂ ≤ Γ) :
    SysBathGibbs.kmsNorm β H (SysBathGibbs.comm (A₁ * A₂) O) ^ 2 ≤
      2 * Γ ^ 2 * (SysBathGibbs.kmsNorm β H (SysBathGibbs.comm A₁ O) ^ 2 +
        SysBathGibbs.kmsNorm β H (SysBathGibbs.comm A₂ O) ^ 2) := by sorry

end MFInterchange
