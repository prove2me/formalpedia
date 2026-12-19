-- Prove2me | Theorems.hex_7f.hex_9e.Thm_RobustTechReg_proposition_1
-- name    : RobustTechReg.proposition_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:10.62499+00:00
-- url     : https://prove2.me/theorems/7f9e1781-e1ec-5e2c-95d5-0dfaf6dad2a4
-- title:
--   Proposition 1 — dual robustness iff limit with option or the floor quota at $\bar\ell$ (corrected)
-- statement:
--   **Proposition 1.** Let $\varphi\in\Phi$. It is dually robust if and only if it is a limit-with-option mechanism induced by $\bar\ell$ or is equivalent to the exceptional floor quota that is $0$ off $\bar\ell$ and $-\infty$ at $\bar\ell$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "to ease exposition, we will assume ℓ̄ is the unique solution" (§3, p. 16) → hypothesis UniquePrincipalOpt S; reason: the standing assumption of §3, used in the proof of this result
--   - correction: "φ is dually-robust if and only if it is a limit with option mechanism induced by ℓ̄" → φ is dually robust iff it is limit-with-option or equivalent to the exceptional floor quota; reason: the paper itself (p. 55, after Lemma 3) identifies the only floor-robust mechanism as equivalent to φ' = 0 off ℓ̄, φ'_ℓ̄ = −∞, which is dually robust but violates the limit condition; adding exactly that equivalence class preserves the full mechanism domain
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Proposition 1, p. 22

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 1** (arXiv:2408.17398v2, Proposition 1, p. 22; corrected by the floor-quota
exception identified in Appendix A.4). An adaptive mechanism `φ` is dually robust iff it is a
limit-with-option mechanism induced by `ℓ̄` or is equivalent to the exceptional floor quota.

**Formalization Note** The source itself states that the only floor-robust mechanism is equivalent
to `φ' = 0` off `ℓ̄`, `φ'_{ℓ̄} = −∞`, and then restricts the remainder of the proof to
`φ > −∞` (p. 55). Keeping that class as the second branch repairs the printed iff without
discarding any other mechanism. `ℓ̄` is the a.s. unique direct-experimentation solution (p. 16). -/
theorem proposition_1 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (φ : L.Lvl → Ω → EReal) (hφ : InPhi S φ) :
    SolvesD S φ ↔ IsLimitWithOption S φ ℓbar ∨ IsFloorQuota S φ ℓbar := by sorry

end RobustTechReg
