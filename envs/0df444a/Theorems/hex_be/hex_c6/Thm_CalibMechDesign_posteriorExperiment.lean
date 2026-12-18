-- Prove2me | Theorems.hex_be.hex_c6.Thm_CalibMechDesign_posteriorExperiment
-- name    : CalibMechDesign.posteriorExperiment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:00:11.674904+00:00
-- url     : https://prove2.me/theorems/bec61556-df6b-5ad5-aa2c-939d76181bd9
-- title:
--   The posterior of a calibrated signal induces a Bayes-plausible experiment
-- statement:
--   Let $p$ be the state prior, $\pi_\omega$ the measurable signal generated from the uniform device conditional on state $\omega$, and $T$ a measurable posterior map for this signal. Let $\tau$ denote its signal law. Set $\beta_\omega=(T\circ\pi_\omega)_*\lambda$. Each $\beta_\omega$ is a probability measure, their prior mixture is $T_*\tau$, and for each measurable set $D$ of beliefs,
--   $$p(\omega)\beta_\omega(D)=\int_D\mu(\omega)\,d(T_*\tau)(\mu).$$
--
--   This constructs the disclosure experiment directly from the calibrated information structure.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix B, pp. 38–39, construction of T and posterior marginal immediately after (B.2).

import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

open MeasureTheory
open CalibMechDesign
open scoped ENNReal

theorem CalibMechDesign.posteriorExperiment {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (p : Ω → ℝ) (π : Ω → unitInterval → X) (T : X → Belief Ω)
    (hπ : ∀ ω, Measurable (π ω)) (hT : IsPosteriorMap p π T) :
    let β := fun ω => (volume : Measure unitInterval).map (T ∘ π ω)
    IsExperiment β ∧ beliefDist p β = (signalDist p π).map T ∧ BayesPlausible p β := by sorry
