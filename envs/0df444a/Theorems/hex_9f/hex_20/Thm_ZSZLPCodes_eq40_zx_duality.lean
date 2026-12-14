-- Prove2me | Theorems.hex_9f.hex_20.Thm_ZSZLPCodes_eq40_zx_duality
-- name    : ZSZLPCodes.eq40_zx_duality
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:13.736874+00:00
-- url     : https://prove2.me/theorems/9f20bdd9-0b89-5cd9-a1f9-b8c25568721f
-- title:
--   Section 4, Eq. (40) — $P_\theta L[p]P_\theta^{-1}=R[\phi(\bar p)]$ and the automorphism-fold ZX-duality $H_Z=P_\theta^{\oplus2}H_XP_\theta^{\oplus5}\Pi_{23}$
-- statement:
--   Let $G$ be a finite group, $\phi$ a group automorphism of $G$, $\theta(g)=\phi(g^{-1})$ and $P_\theta$ its permutation matrix.
--
--   1. (eq. (37)) For every $p\in\mathbb F_2[G]$, $P_\theta L[p]P_\theta^{-1}=R[\phi(\bar p)]$.
--   2. (eq. (40)) If $\phi^2=1$, then for all $a,b\in\mathbb F_2[G]$ with $c=\phi(\bar a)$, $d=\phi(\bar b)$, the code (1) with $A=L[a]$, $B=L[b]$, $C=R[c]$, $D=R[d]$ satisfies
--   $$H_Z=P_\theta^{\oplus2}\,H_X\,P_\theta^{\oplus5}\,\Pi_{23}.$$
--
--   Differences from the source:
--   - encoding: P_θ⁻¹, P_θ^{⊕k}, Π₂₃ → Matrix inverse of the permutation matrix; explicit block-diagonal and block-swap matrices on Fin k × G; reason: Lean convention; same matrices
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 4, eqs. (36)–(40), pp. 26–27

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
import Definitions.hex_19.hex_f3.Def_ZSZLPCodes_AutomorphismFold

namespace ZSZLPCodes

/-- arXiv:2607.27644v1, Section 4, eqs. (37)–(40) (p. 27), for every finite group `G` and group
automorphism `ϕ`, with `θ(g) = ϕ(g⁻¹)`: (i) `P_θ L[p] P_θ⁻¹ = R[ϕ(p̄)]` for every `p ∈ F₂[G]`;
(ii) if `ϕ² = 1`, then for all `a, b` and `c = ϕ(ā)`, `d = ϕ(b̄)`, the code (1) with
`A = L[a], B = L[b], C = R[c], D = R[d]` satisfies `H_Z = P_θ^{⊕2} H_X P_θ^{⊕5} Π₂₃`. -/
theorem eq40_zx_duality {G : Type*} [Group G] [Fintype G] [DecidableEq G] (ϕ : G ≃* G) :
    (∀ p : GA G, Ptheta ϕ * leftReg p * (Ptheta ϕ)⁻¹ = rightReg (foldSeed ϕ p)) ∧
      ((∀ g : G, ϕ (ϕ g) = g) → ∀ a b : GA G,
        lpHZ a b (foldSeed ϕ a) (foldSeed ϕ b) =
          blockDiag 2 (Ptheta ϕ) * lpHX a b (foldSeed ϕ a) (foldSeed ϕ b) *
            blockDiag 5 (Ptheta ϕ) * Pi23) := by sorry

end ZSZLPCodes
