-- Prove2me | Theorems.hex_c0.hex_6b.Thm_WitnessExpansion_theorem_2
-- name    : WitnessExpansion.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:07.930012+00:00
-- url     : https://prove2.me/theorems/c06b64d3-9763-5ee3-8512-ae9a2f4c1cc9
-- title:
--   Theorem 2 — WE criterion for entanglement
-- statement:
--   For every state $\rho$ on $\mathcal H_A\otimes\mathcal H_B$ with $\dim\mathcal H_A=\dim\mathcal H_B=d$ and $\alpha\in\mathbb N_+$:
--   $$\|\rho\|^\alpha_{\tilde S,U_{\rm loc}(d,d),\alpha}=1+\sum_{\ell=1}^\alpha\binom\alpha\ell(-1)^\ell\sum_{\pi,\omega\in S_\ell}\mathrm{Wg}_d(\pi\omega)\,\mathrm{Tr}\big[(P^{(\ell),A}_\pi\otimes P^{(\ell),B}_\omega)\rho^{\otimes\ell}\big]\quad(25),$$
--   where $P^{(\ell)}_\pi(|\psi_1\rangle\otimes\cdots\otimes|\psi_\ell\rangle)=|\psi_{\pi^{-1}(1)}\rangle\otimes\cdots\otimes|\psi_{\pi^{-1}(\ell)}\rangle$ (26) and $\mathrm{Wg}_d$ is the unitary Weingarten function; and the separable threshold is $C_{\tilde S,U_{\rm loc}(d,d),\alpha}=\left(\frac{d-1}{d+\alpha-1}\right)^{1/\alpha}$ (27).
--
--   Differences from the source:
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
--   - encoding: the unitary Weingarten function Wg_d on S_ℓ → weingarten d ℓ: (G⁺)_{e,π} with G_{σ,τ} = d^{#cycles(σ⁻¹τ)} and G⁺ the Moore–Penrose pseudo-inverse (functional calculus x ↦ x⁻¹); reason: the Collins–Śniady definition, valid also for ℓ > d where G is singular; for ℓ ≤ d it is G⁻¹
--   - encoding: (C^d ⊗ C^d)^{⊗ℓ} with P^{(ℓ),A}_π ⊗ P^{(ℓ),B}_ω → Fin ℓ → Fin d × Fin d with bipPermOp π ω and tensorPow ρ ℓ; reason: relabelling of the tensor factors
-- source:
--   arXiv:2606.27105v1, Theorem 2, p. 7

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 2** (WE criterion for entanglement), arXiv:2606.27105v1, p. 7. For every state `ρ` on
`ℂ^d ⊗ ℂ^d` and `α ∈ ℕ₊`,
`‖ρ‖^α_{S̃,U_loc(d,d),α} = 1 + Σ_{ℓ=1}^α C(α,ℓ)(−1)^ℓ Σ_{π,ω∈S_ℓ} Wg_d(πω)
Tr[(P^{(ℓ),A}_π ⊗ P^{(ℓ),B}_ω) ρ^{⊗ℓ}]` (25), with `P^{(ℓ)}_π` the permutation operator (26) and
`Wg_d` the unitary Weingarten function (pseudo-inverse definition, valid for every `ℓ`); and the
separable threshold is `C_{S̃,U_loc(d,d),α} = ((d−1)/(d+α−1))^{1/α}` (27). -/
theorem theorem_2 (d : ℕ) (α : ℕ) (hα : 1 ≤ α) (ρ : Matrix (Bip d) (Bip d) ℂ)
    (hρ : IsState ρ) :
    ((weMoment (swapStd d) (localUnitaries d) α ρ : ℝ) : ℂ) =
      1 + ∑ ℓ ∈ Finset.Icc 1 α, (α.choose ℓ : ℂ) * (-1) ^ ℓ *
        ∑ π : Equiv.Perm (Fin ℓ), ∑ ω : Equiv.Perm (Fin ℓ),
          (weingarten d ℓ (π * ω) : ℂ) * (bipPermOp π ω * tensorPow ρ ℓ).trace ∧
    weThreshold (swapStd d) (localUnitaries d) α (sepStates d) =
      (((d : ℝ) - 1) / ((d : ℝ) + α - 1)) ^ ((α : ℝ)⁻¹) := by sorry

end WitnessExpansion
