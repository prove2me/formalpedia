-- Prove2me | Theorems.hex_a3.hex_07.Thm_RedundancyFreeHam_eq_67
-- name    : RedundancyFreeHam.eq_67
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:46.116527+00:00
-- url     : https://prove2.me/theorems/a3077bef-f084-55b5-b1fc-09e1c2ca75c2
-- title:
--   Eq. (67): $I(A:B)_{\rho_\beta}\le\sum_{i\in\partial}\beta|J_i|\tanh(\beta|J_i|)\le\beta^2\sum_{i\in\partial}J_i^2$
-- statement:
--   Let $H=\sum_iJ_iO_i$ act on a bipartite system $A\otimes B$, with Hermitian $O_i$, $\|O_i\|\le1$, forming a redundancy-free family, and let $\partial(A:B)$ be the set of terms supported neither inside $A$ nor inside $B$. For every $\beta\ge0$ the Gibbs state $\rho_\beta=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$ satisfies
--
--   $$I(A:B)_{\rho_\beta}\le\sum_{i\in\partial(A:B)}\beta|J_i|\tanh(\beta|J_i|)\le\beta^2\sum_{i\in\partial(A:B)}J_i^2\qquad(67).$$
--
--   Compared with the general area law $I(A:B)\le2\beta\sum_{\partial}|J_i|$ (66), the redundancy-free bound gains a factor of $\beta$ and holds for every realization, at every $\beta$, with no degree assumption.
--
--   Differences from the source:
--   - reading: terms O_i of a redundancy-free Hamiltonian with ‖O_i‖ ≤ 1 → Hermitian O_i; reason: a Hamiltonian's terms are Hermitian
--   - encoding: a bipartition A | B of the physical sites; terms whose supports intersect both sides → a two-factor tensor product A ⊗ B; terms not of the form M ⊗ I nor I ⊗ M; reason: grouping the sites of each side into one factor changes no instance
-- source:
--   arXiv:2610.03697v1, Eq. (67) (Section V C, mutual information bound), p. 20 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Eq. (67), p. 20)

import Mathlib
import Definitions.hex_7a.hex_9f.Def_RedundancyFreeHam_Correlation

namespace RedundancyFreeHam

/-- **Mutual information bound** (arXiv:2610.03697v1, Eq. (67), p. 20). Let `H = Σ_i J_i O_i` on a
bipartite system `A ⊗ B` with Hermitian `O_i`, `‖O_i‖ ≤ 1`, forming a redundancy-free family, and
let `∂(A:B)` be the terms supported neither in `A` nor in `B`. For every `β ≥ 0` the Gibbs state
`ρ_β = e^{−βH}/Tr e^{−βH}` satisfies
`I(A:B)_{ρ_β} ≤ Σ_{i∈∂(A:B)} β|J_i| tanh(β|J_i|) ≤ β² Σ_{i∈∂(A:B)} J_i²`. -/
theorem eq_67 {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (O : ι → Matrix (α × β) (α × β) ℂ)
    (hHerm : ∀ i, (O i).IsHermitian) (hNorm : ∀ i, opNorm (O i) ≤ 1) (hRF : IsRedundancyFree O)
    (J : ι → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    mutualInfo (gibbsState b (hamiltonian J O)) ≤
        ∑ i ∈ crossingTerms O, b * |J i| * Real.tanh (b * |J i|) ∧
      ∑ i ∈ crossingTerms O, b * |J i| * Real.tanh (b * |J i|) ≤
        b ^ 2 * ∑ i ∈ crossingTerms O, J i ^ 2 := by sorry

end RedundancyFreeHam
