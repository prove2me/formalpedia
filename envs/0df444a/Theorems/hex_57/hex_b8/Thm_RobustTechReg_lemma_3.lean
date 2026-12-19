-- Prove2me | Theorems.hex_57.hex_b8.Thm_RobustTechReg_lemma_3
-- name    : RobustTechReg.lemma_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:56.320581+00:00
-- url     : https://prove2.me/theorems/57b8a022-8a55-53de-b0d2-e69ce4f57b81
-- title:
--   Lemma 3 — an infinite subsidy of a dually-robust mechanism occurs only at $\bar\ell$ (corrected: on the event)
-- statement:
--   **Lemma 3.** If $\varphi\in\Phi^*$ and $s$ is a $\mathcal G$-stopping level with $\varphi_s=-\infty$ with positive probability, then $s=\bar\ell$ almost surely on the event $\{\varphi_s=-\infty\}$.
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
--   - correction: "then s = ℓ̄ almost surely" → s = ℓ̄ almost surely on {φ_s = −∞}; reason: the proof shows the agent stops at ℓ̄ where the subsidy is infinite; the global form fails for the quota φ' (0 off ℓ̄, −∞ at ℓ̄), which the paper (p. 55) calls dually robust, with s = ℓ̄ on an event B ∈ G_ℓ̄ of probability in (0,1) and s = L off B whenever ℓ̄ < L there. Excluded: nothing; the conclusion is localized
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 3, p. 55

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 3** (arXiv:2408.17398v2, Lemma 3, p. 55; corrected: conclusion on the event). If `φ ∈ Φ*`
and `s` is a `G`-stopping level with `φ_s = −∞` with positive probability, then `s = ℓ̄` almost
surely on the event `{φ_s = −∞}`.

**Formalization Note** The printed conclusion "`s = ℓ̄` almost surely" is stated on the event
`{φ_s = −∞}`, where the proof establishes it: the printed global form fails for the quota
`φ' = 0` off `ℓ̄`, `φ'_{ℓ̄} = −∞`, which the paper (p. 55) lists as dually robust, with
`s = ℓ̄` on an event `B ∈ G_{ℓ̄}` of probability in `(0,1)` and `s = L` off it. `ℓ̄` is the a.s.
unique direct-experimentation solution (p. 16). -/
theorem lemma_3 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (φ : L.Lvl → Ω → EReal) (hφ : SolvesD S φ) (s : Ω → L.Lvl)
    (hs : IsStopLevel S.G s) (hpos : 0 < M.P {ω | φ (s ω) ω = ⊥}) :
    ∀ᵐ ω ∂M.P, φ (s ω) ω = ⊥ → s ω = ℓbar ω := by sorry

end RobustTechReg
