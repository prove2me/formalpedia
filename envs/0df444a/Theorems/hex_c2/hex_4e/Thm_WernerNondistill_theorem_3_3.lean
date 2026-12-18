-- Prove2me | Theorems.hex_c2.hex_4e.Thm_WernerNondistill_theorem_3_3
-- name    : WernerNondistill.theorem_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:43.764461+00:00
-- url     : https://prove2.me/theorems/c24eba79-1a66-5f5f-a73f-191b6d827dfe
-- title:
--   Theorem 3.3 — qubit-marginal formulation: endpoint nonnegativity $\iff H_k(\psi)\succeq0$, and $\langle\delta,H_k(\psi)\delta\rangle=q_k(-\frac12,C)$
-- statement:
--   Fix $k\ge1$ and finite-dimensional $U_1,\dots,U_k$. The following are equivalent: (1) $q_k(-\frac12,C)\ge0$ for every $C\in L(U_1\otimes\cdots\otimes U_k)$ with $\mathrm{rank}C\le2$; (2) $H_k(\psi)\succeq0$ for every unit vector $\psi\in U_1\otimes\cdots\otimes U_k\otimes\mathbb C^2$ with $\rho_Q=\frac12I_Q$. Moreover, for $C,\psi,\delta$ as in (25) (orthonormal $e_1,e_2$, arbitrary $d_1,d_2$),
--   $$\langle\delta,H_k(\psi)\delta\rangle=q_k(-\tfrac12,C)\qquad(28).$$
--
--   Differences from the source:
--   - encoding: unit vector ψ satisfying (22) → IsAdmissible ψ (unit norm and qubit marginal ½ I); reason: same condition
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Theorem 3.3, p. 6

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Theorem 3.3, p. 6: "(Qubit-marginal formulation). For fixed `U1, …, Uk`, the following are
equivalent: (1) `q_k(−1/2, C) ≥ 0` for every `C ∈ L(U1 ⊗ ⋯ ⊗ Uk)` with `rank C ≤ 2`; (2) `H_k(ψ) ⪰ 0`
for every unit vector `ψ` satisfying Equation (22). More precisely, for `C, ψ, δ` as in
Equation (25), `⟨δ, H_k(ψ)δ⟩ = q_k(−1/2, C)` (28)."

Section 3.2 fixes `k ≥ 1`; `U_i = ℂ^{ι i}` of arbitrary finite dimension.
-/

open Matrix
open scoped ComplexOrder

namespace WernerNondistill

/-- **Theorem 3.3** (qubit-marginal formulation). For fixed `k ≥ 1` and `U1, …, Uk`:
`q_k(−1/2, C) ≥ 0` for every `C` of rank at most two iff `H_k(ψ) ⪰ 0` for every unit `ψ` with
`ρ_Q = I/2`; and for `C, ψ, δ` as in (25), `⟨δ, H_k(ψ) δ⟩ = q_k(−1/2, C)`. -/
theorem theorem_3_3 (k : ℕ) (hk : 1 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] :
    ((∀ C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ, C.rank ≤ 2 → 0 ≤ qForm (-1 / 2) C) ↔
      ∀ ψ : (∀ i, ι i) × Fin 2 → ℂ, IsAdmissible ψ → (Hk ψ).PosSemidef) ∧
    ∀ e d : Fin 2 → (∀ i, ι i) → ℂ, IsOrthonormalPair e →
      star (contrDelta d) ⬝ᵥ (Hk (contrPsi e) *ᵥ contrDelta d) =
        ((qForm (-1 / 2) (contrC e d) : ℝ) : ℂ) := by sorry

end WernerNondistill
