-- Prove2me | Theorems.hex_59.hex_8c.Thm_CalibMechDesign_corollary_1
-- name    : CalibMechDesign.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:35.19521+00:00
-- url     : https://prove2.me/theorems/598c565f-cc34-5b79-b457-1fe95621fce3
-- title:
--   Corollary 1 — optimal two-stage (calibrated) mechanisms with at most |Ω| beliefs (allocation rules)
-- statement:
--   Single agent, any designer payoff $w:A\times\Theta\times\Omega\to\mathbb R$. (i) Some incentive compatible and individually rational two-stage mechanism whose experiment induces at most $|\Omega|$ beliefs is optimal for the designer among all IC and IR two-stage mechanisms. (ii) Equivalently for calibrated mechanisms: some IC and IR calibrated mechanism whose calibrated information structure takes at most $|\Omega|$ values (at most $|\Omega|$ allocation rules) is optimal among all IC and IR calibrated mechanisms. So it is without loss of generality to restrict attention to two-stage mechanisms that induce at most $|\Omega|$ beliefs, i.e. to calibrated mechanisms that induce at most $|\Omega|$ allocation rules.
--
--   Differences from the source:
--   - reading: it is without loss of generality to restrict attention to two-stage mechanisms that induce at most |Ω| beliefs (calibrated mechanisms that induce at most |Ω| allocation rules) → for every designer payoff w an optimal IC/IR two-stage mechanism with τ_β carried by at most |Ω| beliefs exists, and an optimal IC/IR calibrated mechanism whose π_φ takes at most |Ω| values exists; reason: the paper prints no proof; the concavification recipe of Section 3 (PDF 14–15) attains the optimum with at most |Ω| posteriors; the reading 'every outcome distribution is preserved' is not intended, since Step 2 of Theorem 4's proof (PDF 61) needs up to |A||Θ||Ω| beliefs for that
--   - reading: β Bayes plausible: the distribution of posteriors has mean µ0 (footnote 19) → consistency form µ0(ω)β(D|ω) = ∫_D µ(ω) τ_β(dµ) for every ω and Borel D, τ_β = µ0 ⊗ β; reason: the text (PDF 14: µ is the designer's belief conditional on observing µ) and the proofs (PDF 41, 48) use the consistency of the labels, which implies the mean condition; under the mean-only reading the two-stage-to-calibrated direction fails (two states, β(·|ω1) = δ_µa, β(·|ω2) = δ_µb with mean µ0 and µa ≠ δ_ω1: the agent learns the state, not µa)
--   - reading: IC(θ,s*) and IR(θ,s*) for every signal s* on the support of π_φ, conditioning on (θ,s*) → for almost every signal (every state of positive prior and Lebesgue-a.e. ε), conditioning through a measurable posterior map T (disintegration of µ0 ⊗ λ along the signal, as in Appendix B); reason: conditional expectations given a continuous signal are defined only almost everywhere; for a calibrated structure with finite support this is every signal in the support
--   - encoding: constraints stated with the posterior belief ∝ µ(ω) f(θ|ω) → constraints multiplied by the nonnegative normalizing constant; a type with probability zero given the signal or belief is unconstrained; reason: its posterior is undefined (Bayes' rule with a zero denominator); no other instance changes
--   - encoding: Δ(Ω), Δ(A), ε ~ U[0,1] → points of stdSimplex (finite sets) with the subspace Borel σ-algebra; ε ∈ unitInterval with Lebesgue measure volume; reason: Lean convention; same objects
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Corollary 1, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

namespace CalibMechDesign

/-- **Corollary 1** (Support of calibrated information structures; Doval and Smolin, Calibrated
Mechanism Design, arXiv:2512.17858v2, Corollary 1, p. 16 (PDF 17)). It is without loss of
generality to restrict attention to two-stage mechanisms that induce at most `|Ω|` beliefs; in
other words, to calibrated mechanisms that induce at most `|Ω|` allocation rules.

Formally, for every designer payoff `w`: (i) some IC and IR two-stage mechanism whose experiment
induces at most `|Ω|` beliefs is optimal among all IC and IR two-stage mechanisms; (ii) some IC and
IR calibrated mechanism whose calibrated information structure takes at most `|Ω|` values is
optimal among all IC and IR calibrated mechanisms.

**Formalization Note.** "Without loss of generality" is read as a statement about the designer's
optimal payoff (the paper prints no proof; the concavification argument of Section 3 attains the
optimum with at most `|Ω|` posteriors). It does not claim that every outcome distribution is
implementable with `|Ω|` beliefs (Step 2 of the proof of Theorem 4, PDF 61, needs up to
`|A||Θ||Ω|`). -/
theorem corollary_1 {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] (M : Model Ω Θ A)
    (w : A → Θ → Ω → ℝ) :
    (∃ β α, IsICIRTwoStage M β α ∧ InducesAtMostBeliefs M.μ0 β (Fintype.card Ω) ∧
        ∀ β' α', IsICIRTwoStage M β' α' → twoStageValue M w β' α' ≤ twoStageValue M w β α) ∧
      (∃ φ, IsMechanism φ ∧ CalibICIR M φ ∧ InducesAtMostRules φ (Fintype.card Ω) ∧
        ∀ φ', IsMechanism φ' → CalibICIR M φ' → calibValue M w φ' ≤ calibValue M w φ) := by sorry

end CalibMechDesign
