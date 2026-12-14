-- Prove2me | Theorems.hex_73.hex_97.Thm_WitnessExpansion_theorem_9
-- name    : WitnessExpansion.theorem_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:50:23.271982+00:00
-- url     : https://prove2.me/theorems/73979c24-9de9-597b-92c0-8278a138138c
-- title:
--   Theorem 9 — exact incoherent threshold
-- statement:
--   For $d\ge2$ and every real $\alpha\ge1$: every incoherent state $\sigma$ has $\|\sigma\|_{\tilde\Xi,U_{\rm diag}(d),\alpha}=1$ (B19), hence $C_{\tilde\Xi,U_{\rm diag}(d),\alpha}=1$ (B20).
--
--   Differences from the source:
--   - encoding: real-order WE norm (∫_G Tr(U†W̃Uρ)^α dμ_G)^{1/α} (Eq. (8)) → weMomentR / weNormR with Real.rpow; base Re Tr(U†W̃Uρ) ≥ 0 for positive semidefinite seeds and states; reason: same quantity; Real.rpow is only applied to nonnegative bases
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
-- source:
--   arXiv:2606.27105v1, Theorem 9, p. 26

import Mathlib
import Definitions.hex_f4.hex_66.Def_WitnessExpansion_Coherence

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 9** (exact incoherent threshold), arXiv:2606.27105v1, p. 26. For every real `α ≥ 1`
and every incoherent state `σ`, `‖σ‖_{Ξ̃,U_diag(d),α} = 1` (B19); hence
`C_{Ξ̃,U_diag(d),α} = 1` (B20). The norm is the real-order norm of Eq. (8). -/
theorem theorem_9 (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα : 1 ≤ α) :
    (∀ σ ∈ incoherent d, weNormR (xiStd d) (diagUnitaries d) α σ = 1) ∧
    weThresholdR (xiStd d) (diagUnitaries d) α (incoherent d) = 1 := by sorry

end WitnessExpansion
