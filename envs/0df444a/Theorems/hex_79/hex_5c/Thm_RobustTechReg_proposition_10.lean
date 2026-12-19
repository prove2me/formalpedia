-- Prove2me | Theorems.hex_79.hex_5c.Thm_RobustTechReg_proposition_10
-- name    : RobustTechReg.proposition_10
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:40.702621+00:00
-- url     : https://prove2.me/theorems/795ca9dd-1489-54d4-9cc0-b3dcf248ae84
-- title:
--   Proposition 10 — undominatedness and dominance under adversarial selection (ASSL)
-- statement:
--   **Proposition 10.** $\varphi^*$ is undominated under ASSL, and $\varphi^*$ dominates under ASSL every other (not equivalent to $\varphi^*$) regular mechanism that is dually-robust under adversarial selection.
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
--   - reading: "all other dually-robust and regular mechanisms" → regular solutions of (D-ADV) not equivalent to φ*; reason: the ASSL analogue of Theorem 2; equivalent mechanisms have identical payoffs
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 10, p. 26

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 10** (arXiv:2408.17398v2, Online Appendix Proposition 10, p. OA-26). `φ*` is
undominated under adversarial selection of stopping levels (ASSL), and `φ*` dominates under ASSL all
other dually-robust (under adversarial selection) and regular mechanisms.

**Formalization Note** "Other" mechanisms are those not equivalent to `φ*` (as in Theorem 2).
`ℓ̄` is the a.s. unique direct-experimentation solution (p. 16). -/
theorem proposition_10 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    UndominatedASSL S (sandbox ℓbar) ∧
      ∀ φ, SolvesDAdv S φ → IsRegular S φ → ¬ EquivMech S φ (sandbox ℓbar) →
        DominatesASSL S (sandbox ℓbar) φ := by sorry

end RobustTechReg
