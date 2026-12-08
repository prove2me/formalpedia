-- Prove2me | Theorems.hex_84.hex_a3.Thm_FBConverseQC_proposition_28
-- name    : FBConverseQC.proposition_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:10.276956+00:00
-- url     : https://prove2.me/theorems/84a3c0d6-134b-5d46-a0d2-fc2a8d680e8d
-- title:
--   Proposition 28: $\chi_\epsilon(\mathcal E,\rho_A)=D^{\mathbf{LC1}}_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\otimes\mathcal E(\rho_A))$
-- statement:
--   For every channel $\mathcal E$, state $\rho_A$ and $\epsilon\in[0,1]$:
--   $$\inf_{\eta_{CA}\in\mathrm{Ens}(\rho_A)}\beta^{\mathbf{ALL}}_\epsilon\big(\mathcal E_{B|A}\eta_{CA}\,\|\,\eta_C\otimes\mathcal E(\rho_A)\big)=\beta^{\mathbf{LC1}}_\epsilon\big(\mathcal E_{B|A}\rho_{\tilde AA}\,\|\,\rho_{\tilde A}\otimes\mathcal E(\rho_A)\big),$$
--   i.e. $\chi_\epsilon(\mathcal E,\rho_A)=D^{\mathbf{LC1}}_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\mathcal E(\rho_A))$ (121), with $\mathbf{LC1}$ one-way LOCC from Alice ($\tilde A$) to Bob ($B$).
--
--   Differences from the source:
--   - encoding: χ_ϵ(E, ρ_A) = D^LC1_ϵ(…) (121) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: max over η_CA ∈ Ens(ρ_A) in Definition 27 → supremum / infimum (⨆ / ⨅); reason: attainment is not established at this point of the paper; the supremum is the value of the maximum whenever it is attained
--   - encoding: C "some finite dimensional system (acting as a classical register)" → C = Fin n for n : ℕ; reason: every finite system is isomorphic to some Fin n
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 28, p. 10

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 28, p. 10, Eq. (121):
`χ_ϵ(E, ρ_A) = D^{LC1}_ϵ(E ρ_{ÃA} ‖ ρ_Ã ⊗ E(ρ_A))`, with `LC1` one-way LOCC from Alice (`Ã`) to Bob
(`B`); stated at the `β` level (`χ_ϵ = −log betaChi`, `D^{LC1}_ϵ = −log β^{LC1}_ϵ`). -/
theorem proposition_28 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (E : QMap a b) (hE : IsCPTP E) (ρ : Matrix a a ℂ) (hρ : IsState ρ)
    (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) :
    ((betaChi ϵ E ρ : ℝ) : EReal) = betaOmega classLC1 ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ E ρ) := by sorry

end FBConverseQC
