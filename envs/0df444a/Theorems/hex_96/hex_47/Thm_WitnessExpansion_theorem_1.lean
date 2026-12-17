-- Prove2me | Theorems.hex_96.hex_47.Thm_WitnessExpansion_theorem_1
-- name    : WitnessExpansion.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:50:56.922491+00:00
-- url     : https://prove2.me/theorems/9647c96f-c0de-5809-8f82-8506785aa0e3
-- title:
--   Theorem 1 — WE criterion for coherence
-- statement:
--   For a state $\rho$ on $\mathbb C^d$, $d\ge2$, and $\alpha\in\mathbb N_+$: $\|\rho\|^\alpha_{\tilde\Xi,U_{\rm diag}(d),\alpha}=\sum_{\ell=0}^\alpha\binom\alpha\ell\left(-\frac1{d-1}\right)^\ell\ell!\sum_{M\in E_\ell}\prod_{j\ne k}\frac{\langle j|\rho|k\rangle^{M_{jk}}}{M_{jk}!}$ (20), and the incoherent threshold is $C_{\tilde\Xi,U_{\rm diag}(d),\alpha}=1$.
--
--   Differences from the source:
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
-- source:
--   arXiv:2606.27105v1, Theorem 1, p. 6

import Mathlib
import Definitions.hex_f4.hex_66.Def_WitnessExpansion_Coherence

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 1** (WE criterion for coherence), arXiv:2606.27105v1, p. 6. For a state `ρ` on `ℂ^d`
(`d ≥ 2`) and `α ∈ ℕ₊`,
`‖ρ‖^α_{Ξ̃,U_diag(d),α} = Σ_{ℓ=0}^α C(α,ℓ)(−1/(d−1))^ℓ ℓ! Σ_{M∈E_ℓ} Π_{j≠k}⟨j|ρ|k⟩^{M_{jk}}/M_{jk}!`
(20), and the threshold for incoherent states is `C_{Ξ̃,U_diag(d),α} = 1`. -/
theorem theorem_1 (d : ℕ) (hd : 2 ≤ d) (α : ℕ) (hα : 1 ≤ α) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsState ρ) :
    ((weMoment (xiStd d) (diagUnitaries d) α ρ : ℝ) : ℂ) =
      ∑ ℓ ∈ Finset.range (α + 1), (α.choose ℓ : ℂ) * (-1 / ((d : ℂ) - 1)) ^ ℓ *
        ((ℓ.factorial : ℂ) * eulerianSum d ℓ ρ) ∧
    weThreshold (xiStd d) (diagUnitaries d) α (incoherent d) = 1 := by sorry

end WitnessExpansion
