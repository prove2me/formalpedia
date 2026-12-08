-- Prove2me | Theorems.hex_49.hex_9e.Thm_FBConverseQC_proposition_26
-- name    : FBConverseQC.proposition_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:31.678509+00:00
-- url     : https://prove2.me/theorems/499e662e-65f8-54bd-b26d-65d913a1ff10
-- title:
--   Proposition 26 (Dual SDP) (corrected: objective $(1-\epsilon)\mu-\mathrm{Tr}\,F_{\tilde AB}(\rho_{\tilde A}\otimes1_B)$): the dual optimum equals $\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$
-- statement:
--   For every channel $\mathcal E$, state $\rho_A$ and $\epsilon\in[0,1]$, the program
--   $$\max\ (1-\epsilon)\mu-\mathrm{Tr}\,F_{\tilde AB}(\rho_{\tilde A}\otimes1_B)\ \text{ s.t. }\ 1_{\tilde A}\otimes G_B+F_{\tilde AB}\ge\mu\,\mathcal E_{B|A}\Phi_{\tilde AA},\ \ \mathrm{Tr}\,G_B\le1,\ \ G_B,F_{\tilde AB},\mu\ge0$$
--   attains its maximum, and the maximum equals $\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$; i.e. $I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)=-\log$ of the dual optimum (108)-(111).
--
--   Differences from the source:
--   - correction: objective (1 − ϵ)µ − Tr F_Ã ρ_Ã in (108), F_Ã undefined → (1 − ϵ)µ − Tr F_ÃB(ρ_Ã ⊗ 1_B) = (1 − ϵ)µ − Tr F_Ã ρ_Ã with F_Ã := Tr_B F_ÃB; reason: the Lagrangian term (104), Tr F_ÃB(R_ÃB − ρ_Ã 1_B), contributes exactly −Tr F_ÃB(ρ_Ã ⊗ 1_B) to the dual objective (the printed (106)-(107) also drop µ before E Φ and this term); planning numerics (5 random instances incl. a rank-deficient ρ) give equality with the primal (96)-(100) to 1e-5; no case is excluded
--   - encoding: I^ALL_ϵ(E, ρ_A) = −log max{…} (108) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: "max" in (108) → existence of a maximiser, stated as a clause; reason: the proof (strict feasibility, Theorem 3.1 of [17]) gives attainment
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 26 (Dual SDP), p. 9

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 26 (Dual SDP), p. 9, Eqs. (108)-(111) (corrected objective):
`I^ALL_ϵ(E, ρ_A) = −log max {(1 − ϵ)µ − Tr F_{ÃB}(ρ_Ã ⊗ 1_B)}` subject to
`1_Ã G_B + F_{ÃB} ≥ µ E_{B|A} Φ_{ÃA}`, `Tr G_B ≤ 1`, `G_B, F_{ÃB}, µ ≥ 0`; stated at the `β` level:
the maximum is attained and equals `β^ALL_ϵ(E, ρ_A)`. -/
theorem proposition_26 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (E : QMap a b) (hE : IsCPTP E) (ρ : Matrix a a ℂ) (hρ : IsState ρ) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ)
    (hϵ1 : ϵ ≤ 1) :
    ∃ p ∈ sdpDualFeas E, (∀ q ∈ sdpDualFeas E, sdpDualObj ϵ ρ q ≤ sdpDualObj ϵ ρ p) ∧
      betaChanALL ϵ E ρ = sdpDualObj ϵ ρ p := by sorry

end FBConverseQC
