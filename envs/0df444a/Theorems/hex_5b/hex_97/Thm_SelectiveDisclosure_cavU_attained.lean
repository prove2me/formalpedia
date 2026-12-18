-- Prove2me | Theorems.hex_5b.hex_97.Thm_SelectiveDisclosure_cavU_attained
-- name    : SelectiveDisclosure.cavU_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:12:35.486744+00:00
-- url     : https://prove2.me/theorems/5b97f13f-cd20-577d-815f-341b94549254
-- title:
--   The commitment value at any belief is attained
-- statement:
--   Let $E$ be an environment with finitely many states and finitely many (at least one) actions, and let $\mu\in\Delta(\Theta)$ be any belief, not necessarily of full support. The supremum defining the commitment value at $\mu$,
--
--   $$
--   \operatorname{cav}\bar u(\mu)=\sup\Big\{\mathbb E_\sigma\bar u:\ \sigma\in\Delta(\Delta(\Theta)),\ \mathbb E_\sigma[\pi]=\mu\Big\},
--   $$
--
--   is attained by some split $\sigma$ of $\mu$, and $\bar u(\mu)\le\operatorname{cav}\bar u(\mu)$.
--
--   This is the existence of an optimal experiment at every interim belief. Equilibrium constructions use it to give the sender an optimal continuation after any history, on or off the path.
--
--   **Formalization Note.** `cavU` and `IsSplitOf` are defined in `Definitions.Def_SelectiveDisclosure_cavU`.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 3, eq. (1) (p. 8): V-bar as the concavification of u-bar, evaluated at interim beliefs

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

theorem cavU_attained {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ σ : MeasureTheory.ProbabilityMeasure (Belief Θ), IsSplitOf μ σ ∧ E.expUBar σ = E.cavU μ ∧
      E.uBar μ ≤ E.cavU μ := by sorry

end SelectiveDisclosure
