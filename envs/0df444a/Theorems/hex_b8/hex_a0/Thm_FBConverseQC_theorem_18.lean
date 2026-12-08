-- Prove2me | Theorems.hex_b8.hex_a0.Thm_FBConverseQC_theorem_18
-- name    : FBConverseQC.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:07.99648+00:00
-- url     : https://prove2.me/theorems/b8a0b49f-aa01-5f18-93ae-431cada0dcec
-- title:
--   Theorem 18 (Entanglement-assisted converse): $\log M^E_\epsilon(\mathcal E,\rho_A)\le I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$
-- statement:
--   Let $\mathcal E\in\mathrm{ops}(A\to B)$, $\epsilon\le1$, and let $Z$ be an entanglement-assisted $(M,\epsilon,\rho_A)$ code for $\mathcal E$ (any finite $A_E,B_E$, any shared state). Then
--   $$M\cdot\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)\le1\qquad\text{and}\qquad M\cdot\inf_{\rho'_A\in\mathrm{states}(A)}\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho'_A)\le1,$$
--   where $\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)=\sup_{\sigma_B}\beta^{\mathbf{ALL}}_\epsilon(\mathcal E_{B|A}\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)$. Equivalently $\log M\le I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$ (43) and $\log M\le\sup_{\rho'_A}I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho'_A)$ (44) for every such code, i.e. for $M^E_\epsilon(\mathcal E,\rho_A)$ and $M^E_\epsilon(\mathcal E)$.
--
--   Differences from the source:
--   - encoding: log M^E_ϵ(E, ρ_A) ≤ I^ALL_ϵ(E, ρ_A) and log M^E_ϵ(E) ≤ max_ρ I^ALL_ϵ(E, ρ), for the largest M → M · β^ALL_ϵ(E, ρ_A) ≤ 1 and M · inf_ρ′ β^ALL_ϵ(E, ρ′) ≤ 1 for every (M, ϵ, ρ_A) code; reason: I = −log β; the bound for the largest M is the bound for every code (M = 1 always has a code), and the product form is equivalent to log M ≤ −log β and true when β = 0, where the log form reads log M ≤ +∞
--   - reading: max_{ρ_A ∈ states(A)} I^ALL_ϵ(E, ρ_A) in (44) → supremum / infimum (⨆ / ⨅); reason: attainment is not established at this point of the paper; the supremum is the value of the maximum whenever it is attained
--   - reading: an entangled state Ψ_{A_E B_E} (Definition 8) → any state Ψ of A_E B_E; reason: the paper treats unassisted codes as the degenerate case (Definition 9) and its proof purifies Ψ; "entangled" names the resource, not a restriction
--   - encoding: ϵ ∈ [0,1] (an error probability) → hypothesis ϵ ≤ 1 only; reason: 0 ≤ ϵ follows from the code hypothesis (the error probability 1 − Pr(Ŵ = W) of a code is ≥ 0), so it is not repeated (trap 36); same instances
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Theorem 18 (Entanglement-assisted converse), p. 5

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_8d.hex_8a.Def_FBConverseQC_Codes

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Theorem 18 (Entanglement-assisted converse), p. 5, Eqs. (43)-(44):
`log M^E_ϵ(E, ρ_A) ≤ I^ALL_ϵ(E, ρ_A)` and `log M^E_ϵ(E) ≤ max_{ρ_A} I^ALL_ϵ(E, ρ_A)`, stated for every
entanglement-assisted `(M, ϵ, ρ_A)` code (any finite `A_E, B_E`, any shared state) in the
multiplicative form `M · β^ALL_ϵ(E, ρ_A) ≤ 1` (equivalent to `log M ≤ −log β`, and free of
`log 0`), the maximum over `ρ_A` read as an infimum of `β` (supremum of `I`). -/
theorem theorem_18 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (E : QMap a b) (hE : IsCPTP E) (ϵ : ℝ) (hϵ1 : ϵ ≤ 1) (ρ : Matrix a a ℂ) (M : ℕ)
    (ae be : Type) [Fintype ae] [DecidableEq ae] [Fintype be] [DecidableEq be]
    (C : EACode a b ae be M) (hC : C.IsCodeFor E ϵ ρ) :
    (M : ℝ) * betaChanALL ϵ E ρ ≤ 1 ∧
      (M : ℝ) * (⨅ ρ' : {ρ' : Matrix a a ℂ // IsState ρ'}, betaChanALL ϵ E ρ'.1) ≤ 1 := by sorry

end FBConverseQC
