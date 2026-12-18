-- Prove2me | Theorems.hex_9b.hex_da.Thm_WitnessExpansion_theorem_10
-- name    : WitnessExpansion.theorem_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:07.877245+00:00
-- url     : https://prove2.me/theorems/9bda5307-1988-5bc2-a5d2-3670337ae5ee
-- title:
--   Theorem 10 — exact separable threshold
-- statement:
--   For $d\ge1$ and every real $\alpha\ge1$, $C_{\tilde S,U_{\rm loc}(d,d),\alpha}=\left(\frac{d-1}{d+\alpha-1}\right)^{1/\alpha}$ (C36); in particular $C_1=\frac{d-1}d$, $C_2=\sqrt{\frac{d-1}{d+1}}$, $C_3=\left(\frac{d-1}{d+2}\right)^{1/3}$ (C37).
--
--   Differences from the source:
--   - encoding: real-order WE norm (∫_G Tr(U†W̃Uρ)^α dμ_G)^{1/α} (Eq. (8)) → weMomentR / weNormR with Real.rpow; base Re Tr(U†W̃Uρ) ≥ 0 for positive semidefinite seeds and states; reason: same quantity; Real.rpow is only applied to nonnegative bases
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
-- source:
--   arXiv:2606.27105v1, Theorem 10, p. 30

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 10** (exact separable threshold), arXiv:2606.27105v1, p. 30. For every real `α ≥ 1`,
`C_{S̃,U_loc(d,d),α} = ((d−1)/(d+α−1))^{1/α}` (C36); in particular `C_1 = (d−1)/d`,
`C_2 = √((d−1)/(d+1))`, `C_3 = ((d−1)/(d+2))^{1/3}` (C37). -/
theorem theorem_10 (d : ℕ) (hd : 1 ≤ d) :
    (∀ α : ℝ, 1 ≤ α → weThresholdR (swapStd d) (localUnitaries d) α (sepStates d) =
      (((d : ℝ) - 1) / ((d : ℝ) + α - 1)) ^ α⁻¹) ∧
    weThresholdR (swapStd d) (localUnitaries d) 1 (sepStates d) = ((d : ℝ) - 1) / d ∧
    weThresholdR (swapStd d) (localUnitaries d) 2 (sepStates d) =
      Real.sqrt (((d : ℝ) - 1) / ((d : ℝ) + 1)) ∧
    weThresholdR (swapStd d) (localUnitaries d) 3 (sepStates d) =
      (((d : ℝ) - 1) / ((d : ℝ) + 2)) ^ (1 / 3 : ℝ) := by sorry

end WitnessExpansion
