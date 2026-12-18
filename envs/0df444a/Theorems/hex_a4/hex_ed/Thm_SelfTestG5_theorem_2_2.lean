-- Prove2me | Theorems.hex_a4.hex_ed.Thm_SelfTestG5_theorem_2_2
-- name    : SelfTestG5.theorem_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:13.965426+00:00
-- url     : https://prove2.me/theorems/a4ed4df3-db32-5539-a51c-9ddeb6b57da8
-- title:
--   Theorem 2.2 (Exact self-test) — every perfect strategy is $|\psi_\star\rangle$ with the ideal effects, up to local isometries and a residual vector
-- statement:
--   Every perfect ($\omega(G_5;\rho,M,N)=1$) finite-dimensional strategy for $G_5$ admits local isometries $W_A:H_A\to\mathbb C^5\otimes K_A$, $W_B:H_B\to\mathbb C^5\otimes K_B$ such that, for every purification $\Omega\in H_A\otimes H_B\otimes H_E$ of $\rho$, there is a normalized residual vector $\chi\in K_A\otimes K_B\otimes H_E$ with, for $W=W_A\otimes W_B\otimes I_E$, $\Phi=|\psi_\star\rangle\otimes\chi$ and all $x,a,y,b$:
--
--   $$W\Omega=\Phi,\quad W(M_{a|x}\otimes I)\Omega=A^\star_{xa}\Phi,\quad W(I\otimes N_{b|y})\Omega=B^\star_{yb}\Phi,\quad W(M_{a|x}\otimes N_{b|y})\Omega=A^\star_{xa}B^\star_{yb}\Phi\quad\text{(2.5)}.$$
--
--   The isometries depend only on the strategy (they are chosen before $\Omega$); $\chi$ may depend on $\Omega$.
--
--   Differences from the source:
--   - encoding: finite-dimensional strategy $(\rho, M, N)$ on Hilbert spaces $H_A$, $H_B$ → a `QuantumParallelRepetition.Strategy G5`: arbitrary finite index types, density matrix, one POVM per question; $p=\mathrm{Re}\,\mathrm{Tr}[\rho(M\otimes N)]$; reason: every finite-dimensional Hilbert space is $\mathbb C^n$; the trace is real for positive operators
--   - encoding: $K_A$, $K_B$, $H_E$ finite-dimensional Hilbert spaces → $K_X=\mathbb C^{k_X}$, $H_E$ any finite index type; a purification is $\Omega$ with $\mathrm{Tr}_E|\Omega\rangle\langle\Omega|=\rho$; reason: finite-dimensional spaces up to isometry
--   - encoding: $\Phi=|\psi_\star\rangle\otimes\chi\in\mathbb C^5\otimes\mathbb C^5\otimes K_A\otimes K_B\otimes H_E$, identity factors suppressed → $\Phi$ on $((\mathbb C^5\otimes K_A)\otimes(\mathbb C^5\otimes K_B))\otimes H_E$ with $\Phi((i,a),(j,b),e)=\psi_\star(i,j)\chi((a,b),e)$; $A^\star_{xa}\Phi$ written $(A^\star_{xa}\otimes I_{K_A})\otimes I\otimes I$ applied to $\Phi$; reason: a fixed reordering of tensor factors so that $W\Omega$ and $\Phi$ live on the same space; same instances
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Theorem 2.2, p. 3–4

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Theorem 2.2 (Exact self-test)** (arXiv:2609.24349v1, pp. 3–4). Every perfect
finite-dimensional strategy for `G5` admits local isometries `W_A : H_A → ℂ⁵ ⊗ K_A`,
`W_B : H_B → ℂ⁵ ⊗ K_B` such that for every purification `Ω ∈ H_A ⊗ H_B ⊗ H_E` of `ρ` there is a
normalized residual vector `χ ∈ K_A ⊗ K_B ⊗ H_E` with, for `W = W_A ⊗ W_B ⊗ I_E` and
`Φ = |ψ⋆⟩ ⊗ χ` and all `x, a, y, b`:
`WΩ = Φ`, `W(M_{a|x} ⊗ I)Ω = A⋆_xa Φ`, `W(I ⊗ N_{b|y})Ω = B⋆_yb Φ`,
`W(M_{a|x} ⊗ N_{b|y})Ω = A⋆_xa B⋆_yb Φ` (2.5). The isometries are chosen before `Ω`. -/
theorem theorem_2_2 (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1) :
    ∃ (kA kB : ℕ) (WA : Matrix (Fin 5 × Fin kA) S.Alice ℂ) (WB : Matrix (Fin 5 × Fin kB) S.Bob ℂ),
      IsIsometry WA ∧ IsIsometry WB ∧
      ∀ (ιE : Type) [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ),
        IsPurification S.state.matrix Ω →
        ∃ χ : (Fin kA × Fin kB) × ιE → ℂ, vnorm χ = 1 ∧
          extractionMap ιE WA WB *ᵥ Ω = tensorPsi χ ∧
          (∀ x a, extractionMap ιE WA WB *ᵥ (aliceOp ((S.aliceMeasurement x).effect a) *ᵥ Ω) =
            aliceOp (Astar x a ⊗ₖ (1 : Matrix (Fin kA) (Fin kA) ℂ)) *ᵥ tensorPsi χ) ∧
          (∀ y b, extractionMap ιE WA WB *ᵥ (bobOp ((S.bobMeasurement y).effect b) *ᵥ Ω) =
            bobOp (Bstar y b ⊗ₖ (1 : Matrix (Fin kB) (Fin kB) ℂ)) *ᵥ tensorPsi χ) ∧
          (∀ x a y b, extractionMap ιE WA WB *ᵥ
              (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) *ᵥ Ω) =
            jointOp (Astar x a ⊗ₖ (1 : Matrix (Fin kA) (Fin kA) ℂ))
              (Bstar y b ⊗ₖ (1 : Matrix (Fin kB) (Fin kB) ℂ)) *ᵥ tensorPsi χ) := by sorry

end SelfTestG5
