-- Prove2me | Theorems.hex_da.hex_97.Thm_WitnessExpansion_theorem_12
-- name    : WitnessExpansion.theorem_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:05.285927+00:00
-- url     : https://prove2.me/theorems/da97f31c-5cfd-513e-b9af-d526167da5b1
-- title:
--   Theorem 12 — WE $\infty$-criterion for entanglement (corrected: $d\ge2$ for (C55))
-- statement:
--   For every state $\rho$ on $\mathbb C^d\otimes\mathbb C^d$, with $|\Phi_d\rangle=\sum_j|j,j\rangle/\sqrt d$ and $\mathrm{ME}_d=\{(U_A\otimes U_B)|\Phi_d\rangle\}$ (C53): the minimum $m=\min_{|\Phi\rangle\in\mathrm{ME}_d}\langle\Phi|\rho^{T_B}|\Phi\rangle$ exists and $\lim_{\alpha\to\infty}\|\rho\|_{\tilde S,U_{\rm loc}(d,d),\alpha}=1-d\,m$ (C54). For $d\ge2$: $\lim_{\alpha\to\infty}C_{\tilde S,U_{\rm loc}(d,d),\alpha}=1$ (C55), $\log C_{\tilde S,U_{\rm loc}(d,d),\alpha}=-\frac{\log(\alpha/(d-1))}\alpha+O(\alpha^{-2})$ (C56) and $C_{\tilde S,U_{\rm loc}(d,d),\alpha}=1-\frac{\log(\alpha/(d-1))}\alpha+O(\log^2\alpha/\alpha^2)$ (C57) as $\alpha\to\infty$.
--
--   Differences from the source:
--   - correction: (C55) lim_{α→∞} C_{S̃,U_loc(d,d),α} = 1 for every d → (C55) for d ≥ 2; reason: at d = 1, S = I, S̃ = 0, every WE norm and C_α vanish (consistent with (C36): ((d−1)/(d+α−1))^{1/α} = 0), so the limit is 0 ≠ 1; the proof's (C69) uses log(d−1), which needs d ≥ 2, and S is a resource witness (p. 7, it detects (|0,1⟩−|1,0⟩)/√2) only for d ≥ 2 (boundary convention)
--   - encoding: (C56)-(C57) for the local dimension d → for d ≥ 2; reason: log(α/(d−1)) is undefined at d = 1; the condition only excludes that undefined case
--   - encoding: min_{|Φ⟩∈ME_d} ⟨Φ|ρ^{T_B}|Φ⟩ → existence of a least element m of {Re⟨Φ|ρ^{T_B}|Φ⟩ | Φ ∈ ME_d} and the limit stated for it; reason: the minimum exists (compact orbit) and ⟨Φ|ρ^{T_B}|Φ⟩ is real
--   - encoding: α → ∞ → α → ∞ through ℕ (Filter.atTop on ℕ), natural-order norms of Eq. (9); reason: the WE α-norm is defined by Eq. (9) for α ∈ ℕ₊
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: O(·) as α → ∞, natural logarithm → Asymptotics.IsBigO at Filter.atTop on ℕ, Real.log; reason: standard meaning; the arguments α/(d−1) and C_α are positive for d ≥ 2, α ≥ 1
-- source:
--   arXiv:2606.27105v1, Theorem 12, p. 32

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 12** (WE ∞-criterion for entanglement), arXiv:2606.27105v1, p. 32. For every state
`ρ` on `ℂ^d ⊗ ℂ^d`, the minimum `m = min_{|Φ⟩∈ME_d} ⟨Φ|ρ^{T_B}|Φ⟩` exists and
`lim_{α→∞} ‖ρ‖_{S̃,U_loc(d,d),α} = 1 − d·m` (C54). For `d ≥ 2`:
`lim_{α→∞} C_{S̃,U_loc(d,d),α} = 1` (C55), `log C_α = −log(α/(d−1))/α + O(1/α²)` (C56) and
`C_α = 1 − log(α/(d−1))/α + O(log²α/α²)` (C57) as `α → ∞`. Limits are along `α ∈ ℕ₊` (Eq. (9));
`log` is the natural logarithm. -/
theorem theorem_12 (d : ℕ) (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ) :
    (∃ m : ℝ, IsLeast {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re} m) ∧
    (∀ m : ℝ, IsLeast {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re} m →
      Tendsto (fun α : ℕ => weNorm (swapStd d) (localUnitaries d) α ρ) atTop
        (𝓝 (1 - (d : ℝ) * m))) ∧
    (2 ≤ d →
      Tendsto (fun α : ℕ => weThreshold (swapStd d) (localUnitaries d) α (sepStates d)) atTop
          (𝓝 1) ∧
      (fun α : ℕ => Real.log (weThreshold (swapStd d) (localUnitaries d) α (sepStates d)) +
          Real.log ((α : ℝ) / ((d : ℝ) - 1)) / α) =O[atTop] (fun α : ℕ => 1 / (α : ℝ) ^ 2) ∧
      (fun α : ℕ => weThreshold (swapStd d) (localUnitaries d) α (sepStates d) -
          (1 - Real.log ((α : ℝ) / ((d : ℝ) - 1)) / α)) =O[atTop]
        (fun α : ℕ => Real.log (α : ℝ) ^ 2 / (α : ℝ) ^ 2)) := by sorry

end WitnessExpansion
