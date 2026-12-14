-- Prove2me | Theorems.hex_4c.hex_5b.Thm_FullNonlocality_theorem_2
-- name    : FullNonlocality.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:15:51.584711+00:00
-- url     : https://prove2.me/theorems/4c5b6c96-c7ac-5eeb-b144-76e3d8a2cd88
-- title:
--   Theorem 2 — a state is fully nonlocal iff some measurements of Alice make every set $\rho^B_{\boldsymbol\alpha}$ of post-measurement states antidistinguishable
-- statement:
--   Let $\rho_{AB}$ be a state on $\mathbb C^{\iota_A}\otimes\mathbb C^{\iota_B}$ (finite-dimensional). Then $\rho_{AB}$ is fully nonlocal (in some finite Bell scenario) if and only if there exist measurements $\{A_{a|x}\}_{a\in[m_A]}$, $x\in[n]$, for Alice such that for every $\boldsymbol\alpha=[\alpha_1,\dots,\alpha_n]\in[m_A]^n$ the family of Bob's post-measurement operators
--   $$\rho^B_{\boldsymbol\alpha}=\big\{\operatorname{Tr}_A[(A_{\alpha_1|1}\otimes\mathbb 1)\rho_{AB}],\ \dots,\ \operatorname{Tr}_A[(A_{\alpha_n|n}\otimes\mathbb 1)\rho_{AB}]\big\}$$
--   is antidistinguishable.
--
--   Differences from the source:
--   - encoding: post-measurement states ρ^B_{a|x} = Tr_A[(A_{a|x} ⊗ 1)ρ_AB] / Tr[(A_{a|x} ⊗ 1)ρ_AB] (Eq. (13)) → the unnormalized operators Tr_A[(A_{a|x} ⊗ 1)ρ_AB]; reason: Eq. (13) is undefined when p(a|x) = 0; for p(a|x) > 0 the operator is a positive multiple of ρ^B_{a|x} and antidistinguishability is scale-invariant; for p(a|x) = 0 it is 0, which every measurement element annihilates, exactly as the proofs (Eqs. (14)-(15) and (B5)) use it
--   - encoding: "a bipartite state", "measurements for Alice" → a density matrix on ιA × ιB for finite types; finitely many settings Fin n with outcomes Fin mA, POVMs; reason: the paper's finite-dimensional, finite-scenario setting (pp. 2-3)
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Theorem 2, p. 4

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_0b.hex_da.Def_FullNonlocality_Antidistinguishable
import Definitions.hex_b6.hex_4d.Def_FullNonlocality_CondOp

set_option autoImplicit false

namespace FullNonlocality

/-- Theorem 2 (arXiv:2604.26605v1, p. 4): a bipartite state `ρ_AB` is fully nonlocal iff there
exist measurements `{A_{a|x}}` for Alice (`n` settings, `mA` outcomes) such that for every choice
`α = [α_1, …, α_n]` of one outcome per setting, Bob's post-measurement operators
`Tr_A[(A_{α_x|x} ⊗ 1) ρ_AB]`, `x ∈ [n]` (Eq. (13) without the normalization by `p(α_x|x)`), are
antidistinguishable. -/
theorem theorem_2 {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (hρ : IsDensityMatrix ρ) :
    IsFullyNonlocalState ρ ↔
      ∃ (n mA : ℕ) (A : Fin n → Fin mA → Matrix ιA ιA ℂ), (∀ x, IsPOVM (A x)) ∧
        ∀ α : Fin n → Fin mA, IsAntidistinguishable (fun x => condOp ρ (A x (α x))) := by sorry

end FullNonlocality
