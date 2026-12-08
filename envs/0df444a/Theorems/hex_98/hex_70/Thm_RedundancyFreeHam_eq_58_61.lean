-- Prove2me | Theorems.hex_98.hex_70.Thm_RedundancyFreeHam_eq_58_61
-- name    : RedundancyFreeHam.eq_58_61
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:07.971402+00:00
-- url     : https://prove2.me/theorems/98700a76-de33-5910-a6a5-5c057e8f5573
-- title:
--   Eqs. (58)–(61) (corrected: $\ell\le r$ in (59)): $H_r$ and the flagged $\tilde H_r$ are NPT at $\beta=1/2r$
-- statement:
--   Let $r\ge1$, $H_r=\sum_{a\in A,b\in B}(X_aX_b+Y_aY_b+Z_aZ_b)$ on two sets $A,B$ of $r$ qubits, and $Q_r(\beta)=\sum_{\ell=0}^{r}(2\ell+1)e^{-2\beta\ell(\ell+1)}$. Writing $\rho_\beta(H)=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$:
--
--   1. if $Q_r(\beta)<r+1$, then $\rho_\beta(H_r)$ is NPT across $A\,|\,B$ (Eq. (60));
--   2. $\rho_\beta(H_r)$ is NPT across $A\,|\,B$ at $\beta=1/(2r)$;
--   3. the flagged Hamiltonian $\tilde H_r$ of Eq. (61) is 3-local and Pauli redundancy-free;
--   4. whenever $\rho_\beta(H_r)$ is NPT across $A\,|\,B$, $\rho_\beta(\tilde H_r)$ is NPT across $(A\cup\text{ancillas})\,|\,(B\cup\text{ancillas})$ for every assignment of the ancillas to the two sides;
--   5. in particular $\rho_{1/(2r)}(\tilde H_r)$ is NPT for every such assignment.
--
--   Thus a 3-local redundancy-free Hamiltonian can be entangled already at temperature $O(1/d)$.
--
--   Differences from the source:
--   - correction: Q_r(β) = Σ_{ℓ=0} (2ℓ+1)e^{−2βℓ(ℓ+1)} with no upper limit (59) → sum over ℓ = 0, …, r; reason: the sector S_A = S_B = r/2 has total spin ℓ = 0, …, r (dimension Σ_{ℓ≤r}(2ℓ+1) = (r+1)²); without the limit the series diverges and the statement is meaningless
--   - reading: the cut A | B of H̃_r (the ancillas' side is not specified) → every assignment of the 3r² ancillas to the two sides; reason: the thermal state of H̃_r is block diagonal in the ancilla Z basis (p. 19), so the argument applies to any assignment
--   - reading: entangled already at β = 1/2r → NPT across A | B at β = 1/(2r), for H_r and for H̃_r; reason: the paper's entanglement witness is the failure of the PPT test
--   - generalization: inverse temperature β ≥ 0 in (60) and in the transfer from H_r to H̃_r → every real β; reason: for β < 0 every summand of Q_r exceeds its β = 0 value, so Q_r ≥ (r+1)² and clause (i) is vacuous; the block-diagonal transfer argument of p. 19 does not use the sign of β; at β ≥ 0 the clauses are the source claims
-- source:
--   arXiv:2610.03697v1, Eqs. (58)-(61) (Section V B, redundancy-free Heisenberg example), p. 18 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Eqs. (58)-(61), pp. 18-19)

import Mathlib
import Definitions.hex_46.hex_df.Def_RedundancyFreeHam_Examples

namespace RedundancyFreeHam

/-- **Redundancy-free Heisenberg example** (arXiv:2610.03697v1, Eqs. (58)–(61), pp. 18–19). For
`r ≥ 1`, with `H_r = Σ_{a∈A, b∈B} (X_aX_b + Y_aY_b + Z_aZ_b)` and
`Q_r(β) = Σ_{ℓ=0}^{r} (2ℓ+1) e^{−2βℓ(ℓ+1)}`:
1. `Q_r(β) < r + 1` implies that `ρ_β(H_r)` is NPT across `A | B` (Eq. (60));
2. `ρ_β(H_r)` is NPT across `A | B` at `β = 1/(2r)`;
3. the flagged Hamiltonian `H̃_r` (Eq. (61)) is 3-local and redundancy-free;
4. whenever `ρ_β(H_r)` is NPT across `A | B`, `ρ_β(H̃_r)` is NPT across `(A ∪ ancillas) | (B ∪
   ancillas)` for every assignment of the ancillas to the two sides;
5. in particular `ρ_β(H̃_r)` is NPT at `β = 1/(2r)` for every such assignment. -/
theorem eq_58_61 (r : ℕ) (hr : 1 ≤ r) :
    (∀ β : ℝ, heisQ r β < r + 1 → IsNPT (heisSideB r) (gibbsState β (heisHam r))) ∧
    IsNPT (heisSideB r) (gibbsState (1 / (2 * r)) (heisHam r)) ∧
    (∀ T, weight (flagString r T) = 3) ∧ PauliRedundancyFree (flagString r) ∧
    (∀ β : ℝ, IsNPT (heisSideB r) (gibbsState β (heisHam r)) →
      ∀ T : Finset (Fin r × Fin r × Fin 3), IsNPT (flagSideB r T) (gibbsState β (flagHam r))) ∧
    ∀ T : Finset (Fin r × Fin r × Fin 3),
      IsNPT (flagSideB r T) (gibbsState (1 / (2 * r)) (flagHam r)) := by sorry

end RedundancyFreeHam
