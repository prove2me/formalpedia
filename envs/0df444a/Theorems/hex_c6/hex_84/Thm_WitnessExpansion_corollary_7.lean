-- Prove2me | Theorems.hex_c6.hex_84.Thm_WitnessExpansion_corollary_7
-- name    : WitnessExpansion.corollary_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:50:56.900392+00:00
-- url     : https://prove2.me/theorems/c6843170-6413-5870-b82c-c7fd38a0e811
-- title:
--   Corollary 7 — WE 2-criterion for coherence
-- statement:
--   For $d\ge2$ and every state $\rho$: $\mathbb E_U[\xi(U,\rho)^2]=\sum_{j\ne k}|\langle j|\rho|k\rangle|^2$ (B22); $\|\rho\|^2_{\tilde\Xi,U_{\rm diag}(d),2}=1+(d-1)^{-2}\sum_{j\ne k}|\langle j|\rho|k\rangle|^2$ and $C_{\tilde\Xi,U_{\rm diag}(d),2}=1$ (B23).
--
--   Differences from the source:
--   - encoding: E_{U∼μ_{U_diag}} = uniform average over θ ∈ [0,2π)^d (B4) → integral against haarProb (diagUnitaries d); reason: the Haar measure of the torus U_diag(d) is the image of the uniform measure on θ
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
-- source:
--   arXiv:2606.27105v1, Corollary 7, p. 26

import Mathlib
import Definitions.hex_f4.hex_66.Def_WitnessExpansion_Coherence

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Corollary 7** (WE 2-criterion for coherence), arXiv:2606.27105v1, p. 26. For a state `ρ`,
`E_U[ξ(U,ρ)²] = Σ_{j≠k} |⟨j|ρ|k⟩|²` (B22); hence
`‖ρ‖²_{Ξ̃,U_diag(d),2} = 1 + (d−1)^{−2} Σ_{j≠k}|⟨j|ρ|k⟩|²` and `C_{Ξ̃,U_diag(d),2} = 1` (B23). -/
theorem corollary_7 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsState ρ) :
    ∫ U, (xiFun d ρ U) ^ 2 ∂(haarProb (diagUnitaries d)) =
      ((∑ j, ∑ k, if j ≠ k then ‖ρ j k‖ ^ 2 else 0 : ℝ) : ℂ) ∧
    weMoment (xiStd d) (diagUnitaries d) 2 ρ =
      1 + ((d : ℝ) - 1)⁻¹ ^ 2 * ∑ j, ∑ k, (if j ≠ k then ‖ρ j k‖ ^ 2 else 0) ∧
    weThreshold (xiStd d) (diagUnitaries d) 2 (incoherent d) = 1 := by sorry

end WitnessExpansion
