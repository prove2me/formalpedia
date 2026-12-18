-- Prove2me | Theorems.hex_98.hex_a7.Thm_RobustTechReg_lemma_14
-- name    : RobustTechReg.lemma_14
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:09.182625+00:00
-- url     : https://prove2.me/theorems/98a70960-647b-5fdf-a400-0c8ebd9f01e1
-- title:
--   Lemma 14 — before $L$, the limit stays below $L$ with positive conditional probability
-- statement:
--   **Lemma 14.** In the case $\bar\ell<L$ with positive probability (Online Appendix I.2), for every $\mathcal G$-stopping level $\ell<L$, $P(\bar\ell<L\mid\mathcal G_\ell)>0$ almost surely.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: Lemma 14 in Online Appendix I.2, "Proof of Theorem 2 when ℓ̄ < L w.p.p." → hypothesis P(ℓ̄ < L) > 0; reason: the case of the subsection in which the lemma is stated; without it the lemma fails when the principal learns nothing about θ and ℓ̄ = L a.s.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Lemma 14, p. 2

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 14** (arXiv:2408.17398v2, Online Appendix Lemma 14, p. OA-2). In the case `ℓ̄ < L` with
positive probability (Online Appendix I.2): for every `G`-stopping level `ℓ < L`,
`P(ℓ̄ < L | G_ℓ) > 0` almost surely.

**Formalization Note** The case hypothesis `P(ℓ̄ < L) > 0` is the heading of Online Appendix I.2,
where the lemma is stated. -/
theorem lemma_14 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (hcase : 0 < M.P {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) (ℓ : Ω → L.Lvl)
    (hℓ : IsStopLevel S.G ℓ) (hlt : ∀ ω, ((ℓ ω : L.Lvl) : ℝ) < L.top) :
    ∀ᵐ ω ∂M.P, 0 < (M.P[({ω' | ((ℓbar ω' : L.Lvl) : ℝ) < L.top} : Set Ω).indicator (fun _ => (1 : ℝ)) |
      stopSigma S.G ℓ]) ω := by sorry

end RobustTechReg
