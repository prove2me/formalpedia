-- Prove2me | Theorems.hex_91.hex_8e.Thm_WitnessExpansion_theorem_11
-- name    : WitnessExpansion.theorem_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:04.304927+00:00
-- url     : https://prove2.me/theorems/918e5fe3-b4cd-57c7-9d3c-a00a8beed33c
-- title:
--   Theorem 11 — the SWAP seed is optimal for the WE 2-criterion
-- statement:
--   Let $O$ be any Hermitian operator on $\mathcal H_A\otimes\mathcal H_B$. If $\|\rho\|_{O,U_{\rm loc}(d,d),2}>C_{O,U_{\rm loc}(d,d),2}$ for a state $\rho$, then $\|\rho\|_{\tilde S,U_{\rm loc}(d,d),2}>C_{\tilde S,U_{\rm loc}(d,d),2}$ (C42).
--
--   Differences from the source:
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
-- source:
--   arXiv:2606.27105v1, Theorem 11, p. 31

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 11** (optimal seed operator of the WE 2-criterion for entanglement),
arXiv:2606.27105v1, p. 31. For every Hermitian operator `O` on `H_A ⊗ H_B` and every state `ρ`, if
the WE 2-criterion built from `O` detects `ρ`, so does the one built from `S̃ = I − S` (C42). The
2-norm of a Hermitian seed is `(E_U[Tr(U†OUρ)²])^{1/2}` (natural square, Eq. (9)). -/
theorem theorem_11 (d : ℕ) (O : Matrix (Bip d) (Bip d) ℂ) (hO : O.IsHermitian)
    (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ)
    (hdet : weThreshold O (localUnitaries d) 2 (sepStates d) < weNorm O (localUnitaries d) 2 ρ) :
    weThreshold (swapStd d) (localUnitaries d) 2 (sepStates d) <
      weNorm (swapStd d) (localUnitaries d) 2 ρ := by sorry

end WitnessExpansion
