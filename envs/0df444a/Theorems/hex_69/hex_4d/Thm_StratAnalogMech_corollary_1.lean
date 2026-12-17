-- Prove2me | Theorems.hex_69.hex_4d.Thm_StratAnalogMech_corollary_1
-- name    : StratAnalogMech.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:23.346623+00:00
-- url     : https://prove2.me/theorems/694dddf1-e1a9-54b3-891c-527bfb6e9530
-- title:
--   Corollary 1 — strategic analogy is the existence of relabellings with positive affine payoff relations
-- statement:
--   Mechanisms $X$ and $X'$ for the same environment are strategically analogous if and only if there are profiles of measurable bijections $\alpha_i:\mathcal A_i\to\mathcal A'_i$, $\tau_i:\mathcal T_i\to\mathcal T_i$ and functions $\kappa_i:\mathcal T_i\to\mathbb R_{++}$, $\lambda_i:\mathcal T_i\to\mathbb R$ such that for every $i$, $t_i$ and pure profile $a$, $U^{X'}_i[t_i,\alpha(a)]=\kappa_i(t_i)\,U^X_i[\tau_i(t_i),a]+\lambda_i(t_i)$ (both sides finite). Both sides are existential, as printed.
--
--   Differences from the source:
--   - generalization: I finite and nonempty; outcome, type and action spaces standard Borel; utilities measurable (footnote 2) → I any finite type; arbitrary measurable spaces; each u_i(t_i, ·) measurable in the outcome; reason: the statement and its proof use only measurability in the outcome, and for I empty both sides hold trivially; every environment and mechanism of the paper is an instance, so the Lean statement specializes to the source
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - encoding: 'every two mechanisms' X = (A, Φ) of the environment → Mechanism E, a bundled structure with action types in Type and a Markov outcome kernel; reason: analogies and comparisons range over all mechanisms of the environment, which needs one type of mechanisms
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Corollary 1, p. 16

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_97.hex_5f.Def_StratAnalogMech_Knowledge
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Corollary 1** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Corollary 1, p. 16). Mechanisms `X` and `X'` for the same environment are
strategically analogous if and only if there are profiles of bijections `α_i : A_i → A'_i`,
`τ_i : T_i → T_i` and functions `κ_i : T_i → ℝ_{++}`, `λ_i : T_i → ℝ` with
`U^{X'}_i[t_i, α(a)] = κ_i(t_i) U^X_i[τ_i(t_i), a] + λ_i(t_i)` for every `i`, `t_i` and `a ∈ A`.

**Formalization Note.** Both sides are existential, as printed. The expected utilities on the
right are payoff situations, hence finite (footnote 2). -/
theorem corollary_1 {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
    {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
    (X X' : Mechanism E) :
    IsStratAnalogous X X' ↔
      ∃ (α : ∀ i, X.A i ≃ᵐ X'.A i) (τ : ∀ i, T i ≃ᵐ T i) (κ lam : ∀ i, T i → ℝ),
        (∀ i (t : T i), 0 < κ i t) ∧
          ∀ i (t : T i) (a : X.Profile),
            FiniteEU E X i (τ i t) (pure X a) ∧ FiniteEU E X' i t (pure X' (actionMap α a)) ∧
              EU E X' i t (pure X' (actionMap α a)) =
                κ i t * EU E X i (τ i t) (pure X a) + lam i t := by sorry

end StratAnalogMech
