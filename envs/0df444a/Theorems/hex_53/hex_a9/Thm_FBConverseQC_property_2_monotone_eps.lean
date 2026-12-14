-- Prove2me | Theorems.hex_53.hex_a9.Thm_FBConverseQC_property_2_monotone_eps
-- name    : FBConverseQC.property_2_monotone_eps
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:53.742614+00:00
-- url     : https://prove2.me/theorems/53a97954-3e09-5fb1-8149-54d6067e9f94
-- title:
--   Property 2 (Section III) (corrected: nondecreasing in $\epsilon$): $\epsilon\mapsto\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$ is nonincreasing
-- statement:
--   For every channel $\mathcal E$, state $\rho_A$ and $0\le\epsilon\le\epsilon'\le1$:
--   $$\beta^{\mathbf{ALL}}_{\epsilon'}(\mathcal E,\rho_A)\le\beta^{\mathbf{ALL}}_{\epsilon}(\mathcal E,\rho_A)\qquad\text{and}\qquad\inf_{\rho'}\beta^{\mathbf{ALL}}_{\epsilon'}(\mathcal E,\rho')\le\inf_{\rho'}\beta^{\mathbf{ALL}}_{\epsilon}(\mathcal E,\rho').$$
--   So the converse $I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$ of Theorem 18 (and its supremum over $\rho_A$) is nondecreasing in $\epsilon$: it decreases as $\epsilon\to0$ decreases, in contrast with the Datta-Hsieh bound, which grows as $\epsilon\to0$.
--
--   Differences from the source:
--   - correction: "our converse is a decreasing function of ϵ" → β^ALL_ϵ(E, ρ) nonincreasing in ϵ, i.e. I^ALL_ϵ(E, ρ) nondecreasing in ϵ (decreasing as ϵ decreases); reason: enlarging ϵ relaxes the constraint 1 − Tr τ0 T ≤ ϵ of Definition 2, so β^ALL_ϵ cannot increase; counterexample to the literal reading: at ϵ = 1 the test T = 0 is feasible, β = 0 and I = +∞, while I^ALL_0 is finite; the intended contrast (the Datta-Hsieh bound grows without bound as ϵ → 0, ours does not) is the corrected statement; no case is excluded
--   - reading: "For a fixed blocklength, the converse of Datta and Hsieh [4] grows slowly, but without bound, as ϵ → 0" → not stated; reason: a claim about another paper’s bound; only the property of this paper’s bound is formalized
--   - encoding: I^ALL_ϵ(E, ρ_A) monotone in ϵ → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Property 2 of the entanglement-assisted bound (Section III, p. 6), p. 6

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section III, property 2 of the entanglement-assisted converse, p. 6
(corrected direction): `ϵ ↦ β^ALL_ϵ(E, ρ_A)` is nonincreasing on `[0,1]`, pointwise in `ρ_A` and
after optimising over `ρ_A`; so the bound `I^ALL_ϵ = −log β^ALL_ϵ` is nondecreasing in `ϵ` and
decreases as `ϵ` decreases (the printed text says "a decreasing function of ϵ"). -/
theorem property_2_monotone_eps {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (E : QMap a b) (hE : IsCPTP E) (ρ : Matrix a a ℂ) (hρ : IsState ρ) (ϵ ϵ' : ℝ) (hϵ0 : 0 ≤ ϵ)
    (hle : ϵ ≤ ϵ') (hϵ1 : ϵ' ≤ 1) :
    betaChanALL ϵ' E ρ ≤ betaChanALL ϵ E ρ ∧
      (⨅ ρ' : {ρ' : Matrix a a ℂ // IsState ρ'}, betaChanALL ϵ' E ρ'.1) ≤
        ⨅ ρ' : {ρ' : Matrix a a ℂ // IsState ρ'}, betaChanALL ϵ E ρ'.1 := by sorry

end FBConverseQC
