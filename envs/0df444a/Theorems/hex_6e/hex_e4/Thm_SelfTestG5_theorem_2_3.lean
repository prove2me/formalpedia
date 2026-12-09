-- Prove2me | Theorems.hex_6e.hex_e4.Thm_SelfTestG5_theorem_2_3
-- name    : SelfTestG5.theorem_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:05.114872+00:00
-- url     : https://prove2.me/theorems/6ee4807f-952c-55df-a3f0-f47d6df9929f
-- title:
--   Theorem 2.3 (Qualitative robustness of the full strategy) — one dimension-independent modulus $r(\varepsilon)\to0$ bounds the state and all effect actions
-- statement:
--   There is a function $r:[0,1]\to[0,2]$, independent of the local dimensions, with $r(0)=0$ and $r(\varepsilon)\to0$ as $\varepsilon\downarrow0$, such that: for every $\varepsilon\in[0,1]$, every finite-dimensional strategy with $\omega(G_5;\rho,M,N)\ge1-\varepsilon$ admits local isometries $W_A:H_A\to\mathbb C^5\otimes K_A$, $W_B:H_B\to\mathbb C^5\otimes K_B$ such that for every purification $\Omega$ of $\rho$ there is a normalized residual vector $\chi$ with, for $W=W_A\otimes W_B\otimes I_E$ and $\Phi=|\psi_\star\rangle\otimes\chi$, simultaneously for all labels
--
--   $$\|W\Omega-\Phi\|,\ \|W(M_{a|x}\otimes I)\Omega-A^\star_{xa}\Phi\|,\ \|W(I\otimes N_{b|y})\Omega-B^\star_{yb}\Phi\|,\ \|W(M_{a|x}\otimes N_{b|y})\Omega-A^\star_{xa}B^\star_{yb}\Phi\|\ \le r(\varepsilon)\quad\text{(2.6)}.$$
--
--   $r$ is chosen before every dimension and strategy; $W_A,W_B$ before $\Omega$; $\chi$ after $\Omega$. No rate is claimed.
--
--   Differences from the source:
--   - encoding: $r:[0,1]\to[0,2]$ → $r:\mathbb R\to\mathbb R$ with $r(\varepsilon)\in[0,2]$ for $\varepsilon\in[0,1]$, $r(0)=0$ and $r\to0$ along $\varepsilon\downarrow0$ (`nhdsWithin 0 (Ioi 0)`); reason: values outside $[0,1]$ are never used; the limit only sees $(0,1]$
--   - encoding: finite-dimensional strategy $(\rho, M, N)$ on Hilbert spaces $H_A$, $H_B$ → a `QuantumParallelRepetition.Strategy G5`: arbitrary finite index types, density matrix, one POVM per question; $p=\mathrm{Re}\,\mathrm{Tr}[\rho(M\otimes N)]$; reason: every finite-dimensional Hilbert space is $\mathbb C^n$; the trace is real for positive operators
--   - encoding: $K_A$, $K_B$, $H_E$ finite-dimensional Hilbert spaces → $K_X=\mathbb C^{k_X}$, $H_E$ any finite index type; a purification is $\Omega$ with $\mathrm{Tr}_E|\Omega\rangle\langle\Omega|=\rho$; reason: finite-dimensional spaces up to isometry
--   - encoding: $\Phi=|\psi_\star\rangle\otimes\chi\in\mathbb C^5\otimes\mathbb C^5\otimes K_A\otimes K_B\otimes H_E$, identity factors suppressed → $\Phi$ on $((\mathbb C^5\otimes K_A)\otimes(\mathbb C^5\otimes K_B))\otimes H_E$ with $\Phi((i,a),(j,b),e)=\psi_\star(i,j)\chi((a,b),e)$; $A^\star_{xa}\Phi$ written $(A^\star_{xa}\otimes I_{K_A})\otimes I\otimes I$ applied to $\Phi$; reason: a fixed reordering of tensor factors so that $W\Omega$ and $\Phi$ live on the same space; same instances
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Theorem 2.3, p. 4

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Theorem 2.3 (Qualitative robustness of the full strategy)** (arXiv:2609.24349v1, p. 4).
There is a function `r : [0, 1] → [0, 2]`, independent of the local dimensions, with `r(0) = 0` and
`r(ε) → 0` as `ε ↓ 0`, such that every finite-dimensional strategy with `ω(G5; ρ, M, N) ≥ 1 − ε`
admits local isometries `W_A`, `W_B` with: for every purification `Ω` of `ρ` there is a
normalized `χ` with, for `W = W_A ⊗ W_B ⊗ I_E`, `Φ = |ψ⋆⟩ ⊗ χ`, and simultaneously for all labels,
`‖WΩ − Φ‖`, `‖W(M_{a|x} ⊗ I)Ω − A⋆_xa Φ‖`, `‖W(I ⊗ N_{b|y})Ω − B⋆_yb Φ‖`,
`‖W(M_{a|x} ⊗ N_{b|y})Ω − A⋆_xa B⋆_yb Φ‖` all at most `r(ε)` (2.6). -/
theorem theorem_2_3 :
    ∃ r : ℝ → ℝ, (∀ ε ∈ Set.Icc (0 : ℝ) 1, r ε ∈ Set.Icc (0 : ℝ) 2) ∧ r 0 = 0 ∧
      Filter.Tendsto r (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ S : SelfTestG5.QPR.Strategy G5,
        1 - ε ≤ S.winProbability →
        ∃ (kA kB : ℕ) (WA : Matrix (Fin 5 × Fin kA) S.Alice ℂ)
          (WB : Matrix (Fin 5 × Fin kB) S.Bob ℂ),
          IsIsometry WA ∧ IsIsometry WB ∧
          ∀ (ιE : Type) [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ),
            IsPurification S.state.matrix Ω →
            ∃ χ : (Fin kA × Fin kB) × ιE → ℂ, vnorm χ = 1 ∧
              vnorm (extractionMap ιE WA WB *ᵥ Ω - tensorPsi χ) ≤ r ε ∧
              (∀ x a, vnorm (extractionMap ιE WA WB *ᵥ
                  (aliceOp ((S.aliceMeasurement x).effect a) *ᵥ Ω) -
                aliceOp (Astar x a ⊗ₖ (1 : Matrix (Fin kA) (Fin kA) ℂ)) *ᵥ tensorPsi χ) ≤ r ε) ∧
              (∀ y b, vnorm (extractionMap ιE WA WB *ᵥ
                  (bobOp ((S.bobMeasurement y).effect b) *ᵥ Ω) -
                bobOp (Bstar y b ⊗ₖ (1 : Matrix (Fin kB) (Fin kB) ℂ)) *ᵥ tensorPsi χ) ≤ r ε) ∧
              (∀ x a y b, vnorm (extractionMap ιE WA WB *ᵥ
                  (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) *ᵥ Ω) -
                jointOp (Astar x a ⊗ₖ (1 : Matrix (Fin kA) (Fin kA) ℂ))
                  (Bstar y b ⊗ₖ (1 : Matrix (Fin kB) (Fin kB) ℂ)) *ᵥ tensorPsi χ) ≤ r ε) := by sorry

end SelfTestG5
