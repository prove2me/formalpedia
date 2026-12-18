-- Prove2me | Theorems.hex_cc.hex_7d.Thm_StratMisrep_proposition_2
-- name    : StratMisrep.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:31.070503+00:00
-- url     : https://prove2.me/theorems/cc7d76de-a828-5464-9d9b-2c1871e0c1db
-- title:
--   Proposition 2 — payoff (non-)equivalence: unique implementable $\mathbf U$ with given lowest-type utilities, monotone in them
-- statement:
--   Fix a monotone and interim feasible allocation rule $\mathbf Q$ and $\{\underline u_i\}_{i=1}^n$ with $\underline u_i \le Q_i(\underline\theta)$ for all $i$. There is a unique interim utility profile $\mathbf U$ with $U_i(\underline\theta) = \underline u_i$ for all $i$ such that $(\mathbf Q, \mathbf U)$ is implementable by a non-coordination mechanism, and it is given by formula (2). Moreover, for every implementable $(\mathbf Q, \mathbf U^\dagger)$ and every agent $i$:
--   - if $U_i(\underline\theta) > U_i^\dagger(\underline\theta)$ then $U_i(\theta_i) \ge U_i^\dagger(\theta_i)$ for every type $\theta_i$;
--   - if $U_i(\underline\theta) = U_i^\dagger(\underline\theta)$ then $U_i(\theta_i) = U_i^\dagger(\theta_i)$ for every type $\theta_i$.
--
--   Differences from the source:
--   - generalization: existence and uniqueness of U → additionally, the unique U equals formula (2) on Θ; reason: formula (2) is the proof's construction (pp. 25–27); dropping the clause gives the printed statement
--   - reading: If Uᵢ(θ̲ᵢ) > U†ᵢ(θ̲ᵢ) (resp. =) for any agent i, then Uᵢ ≥ U†ᵢ (resp. =) for every agent i and every type → for each agent i: Uᵢ(θ̲) > U†ᵢ(θ̲) ⇒ Uᵢ ≥ U†ᵢ on Θ, and Uᵢ(θ̲) = U†ᵢ(θ̲) ⇒ Uᵢ = U†ᵢ on Θ; reason: other agents' lowest-type utilities are unconstrained by agent i's, so the cross-agent reading is false; the proof's last paragraph (p. 27) argues per agent
--   - encoding: direct non-coordination mechanism (s̃, y), expectations over θ₋ᵢ → measurable deterministic recommendations s̃ᵢ : Θ → ℝ₊ and a measurable X-valued allocation rule; E_{θ₋ᵢ} as the integral over the profile law Fⁿ with coordinate i replaced; reason: the definition on pp. 7–8; measurability is what makes the expectations defined; the i-th draw integrates out against a probability measure
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Proposition 2, p. 25

import Mathlib
import Definitions.hex_01.hex_60.Def_StratMisrep_Mechanism
import Definitions.hex_62.hex_87.Def_StratMisrep_InterimFeasible
import Definitions.hex_6b.hex_8d.Def_StratMisrep_formula2

namespace StratMisrep

/-- **Proposition 2** (arXiv:2603.04173v1, Proposition 2, p. 25). Fix a monotone and interim
feasible allocation rule `𝐐` and `{u̲ᵢ}` with `u̲ᵢ ≤ Qᵢ(θ̲)` for all `i`. There is a unique interim
utility profile `𝐔` with `Uᵢ(θ̲) = u̲ᵢ` for all `i` such that `(𝐐, 𝐔)` is implementable by a
non-coordination mechanism (and it is given by formula (2)). Moreover, for every implementable
`(𝐐, 𝐔†)` and every agent `i`: if `Uᵢ(θ̲) > U†ᵢ(θ̲)` then `Uᵢ ≥ U†ᵢ` on `Θ`; if
`Uᵢ(θ̲) = U†ᵢ(θ̲)` then `Uᵢ = U†ᵢ` on `Θ`.

**Formalization Note** Uniqueness is on `Θ`. The two bullets are stated per agent `i`. The clause
"given by formula (2)" is the proof's construction (p. 25–27), added to the conclusion. -/
theorem proposition_2 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (Q : Fin n → ℝ → ℝ) (hQ : ∀ i, MonotoneOn (Q i) (Set.Icc D.lo D.hi))
    (hQf : InterimFeasible D n k Q) (ul : Fin n → ℝ) (hul : ∀ i, ul i ≤ Q i D.lo) :
    (∃ U : Fin n → ℝ → ℝ, (∀ i, U i D.lo = ul i) ∧ Implementable D η k Q U ∧
        ∀ i, ∀ θ ∈ Set.Icc D.lo D.hi, U i θ = formula2 D η (Q i) (ul i) θ) ∧
      (∀ U U' : Fin n → ℝ → ℝ, (∀ i, U i D.lo = ul i) → Implementable D η k Q U →
        (∀ i, U' i D.lo = ul i) → Implementable D η k Q U' →
          ∀ i, ∀ θ ∈ Set.Icc D.lo D.hi, U i θ = U' i θ) ∧
      (∀ U Ud : Fin n → ℝ → ℝ, (∀ i, U i D.lo = ul i) → Implementable D η k Q U →
        Implementable D η k Q Ud → ∀ i,
          (Ud i D.lo < U i D.lo → ∀ θ ∈ Set.Icc D.lo D.hi, Ud i θ ≤ U i θ) ∧
          (U i D.lo = Ud i D.lo → ∀ θ ∈ Set.Icc D.lo D.hi, U i θ = Ud i θ)) := by sorry

end StratMisrep
