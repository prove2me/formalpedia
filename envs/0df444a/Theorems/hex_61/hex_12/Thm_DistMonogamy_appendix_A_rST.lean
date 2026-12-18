-- Prove2me | Theorems.hex_61.hex_12.Thm_DistMonogamy_appendix_A_rST
-- name    : DistMonogamy.appendix_A_rST
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:25.155486+00:00
-- url     : https://prove2.me/theorems/61126ac0-0c9d-5c73-b24a-cc5ffe0566c3
-- title:
--   Appendix A, bound on $r_{ST}$: $r_{ST}\le 2\epsilon/(1-1/d)$
-- statement:
--   Let $A=\mathbb C^d$ with $d\ge2$, let $\sigma_{AB_1\dots B_n}$ be a state, let $S,T\subseteq[n]$ be disjoint, and let $R_S:B_S\to D_S$, $R_T:B_T\to D_T$ be channels ($D\cong C\oplus F$, $C\cong A$, $F$ the flag), $\lambda_S,\lambda_T\in[0,1]$ and $\epsilon\ge0$ with
--   $$\tfrac12\big\|(\mathrm{id}_A\otimes R_S)(\sigma_{AB_S})-\rho^{\lambda_S}_{AD_S}\big\|_1\le\epsilon,\qquad\tfrac12\big\|(\mathrm{id}_A\otimes R_T)(\sigma_{AB_T})-\rho^{\lambda_T}_{AD_T}\big\|_1\le\epsilon.$$
--   Then the joint probability that both processed systems are found in their $C$ subspaces,
--   $$r_{ST}=\operatorname{Tr}\big[(I_A\otimes\Pi^S_C\otimes\Pi^T_C)\,(\mathrm{id}_A\otimes R_S\otimes R_T)(\sigma_{AB_SB_T})\big],$$
--   satisfies $r_{ST}\le 2\epsilon/(1-1/d)$.
--
--   Differences from the source:
--   - generalization: S and T two disjoint k-subsets → S and T any disjoint subsets of [n]; reason: the Appendix A argument (p. 6) never uses |S| = |T| = k; taking k-subsets gives the paper's statement
--   - encoding: r_ST = Tr{(I_A ⊗ Π^S_C ⊗ Π^T_C) U_S U_T |σ̃⟩⟨σ̃| U_S† U_T†} (Eq. (4), Stinespring dilations) → real part of Tr[(1 ⊗ₖ (projC ⊗ₖ projC)) · (id ⊗ₖₘ (R_S ⊗ₖₘ R_T))(marginal₂ S T σ)]; reason: tracing out the dilation environment gives the channel outputs, so both are the same number, which is real (trace of a product of two PSD matrices)
--   - reading: d = dim A (no lower bound printed) → 2 ≤ d; reason: the statement is about extracting an EPR pair with A and the paper's bounds divide by d − 1; at d = 1, ρ^λ is a classical state that a channel can prepare outright, so the statement fails; d ≥ 2 is the implicit standing assumption
--   - encoding: arbitrary finite-dimensional systems B_i; B_S = ⊗_{i∈S} B_i; D_S ≅ C ⊕ F → B_i = ℂ^{m_i} with arbitrary m_i (index type Fin (m i)); B_S the pi type over {i // i ∈ S}; D_S the index type Fin d ⊕ Unit; reason: every finite-dimensional system is ℂ^m for some m; the pi type needs no ordering of S
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Appendix A, bound on r_ST, p. 6

import Mathlib
import Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

open Matrix MatrixMap Kronecker

namespace DistMonogamy

/-- Appendix A, bound on `r_ST`, arXiv:2607.08591v2, p. 6 (the quantity `r_ST` of Eq. (4),
p. 4). In the setting of Proposition 9 (`A = ℂ^d`, `d ≥ 2`; a state `σ_{A B_1 … B_n}`), let
`S`, `T` be disjoint subsets of `[n]` with channels `R_S : B_S → D_S`, `R_T : B_T → D_T`
(`D ≅ C ⊕ F`) and `λ_S, λ_T ∈ [0,1]`, `ϵ ≥ 0` such that
`½ ‖(id_A ⊗ R_S)(σ_{A B_S}) − ρ^{λ_S}‖₁ ≤ ϵ` and `½ ‖(id_A ⊗ R_T)(σ_{A B_T}) − ρ^{λ_T}‖₁ ≤ ϵ`.
Then the joint probability that both processed systems lie in their `C` subspaces,
`r_ST = Tr[(I_A ⊗ Π^S_C ⊗ Π^T_C) (id_A ⊗ R_S ⊗ R_T)(σ_{A B_S B_T})]`, satisfies
`r_ST ≤ 2ϵ/(1 − 1/d)`. -/
theorem appendix_A_rST (n d : ℕ) (hd : 2 ≤ d) (m : Fin n → ℕ)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : IsState σ) (S T : Finset (Fin n)) (hST : Disjoint S T) (lamS lamT ε : ℝ)
    (hlamS : 0 ≤ lamS ∧ lamS ≤ 1) (hlamT : 0 ≤ lamT ∧ lamT ≤ 1) (hε : 0 ≤ ε)
    (RS : MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (RT : MatrixMap ((i : {i // i ∈ T}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (hRS : IsChannel RS) (hRT : IsChannel RT)
    (hS : traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ RS) (marginal S σ)) (rhoLam d lamS) ≤ ε)
    (hT : traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ RT) (marginal T σ)) (rhoLam d lamT) ≤ ε) :
    (Matrix.trace (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (projC d ⊗ₖ projC d)) *
        (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (RS ⊗ₖₘ RT)) (marginal₂ S T σ))).re ≤
      2 * ε / (1 - 1 / (d : ℝ)) := by sorry

end DistMonogamy
