-- Prove2me | Theorems.hex_57.hex_5f.Thm_StratAnalogMech_proposition_2
-- name    : StratAnalogMech.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:41.849542+00:00
-- url     : https://prove2.me/theorems/575f885a-6492-54b2-a47f-50f324e0d5f8
-- title:
--   Proposition 2 — strategic analogy preserves dominant-strategy solvability
-- statement:
--   If $X$ and $X'$ are strategically analogous, then $X$ admits dominant strategies for all agents if and only if $X'$ does.
--
--   Differences from the source:
--   - generalization: I finite and nonempty; outcome, type and action spaces standard Borel; utilities measurable (footnote 2) → I any finite type; arbitrary measurable spaces; each u_i(t_i, ·) measurable in the outcome; reason: the statement and its proof use only measurability in the outcome, and for I empty both sides hold trivially; every environment and mechanism of the paper is an instance, so the Lean statement specializes to the source
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - encoding: 'every two mechanisms' X = (A, Φ) of the environment → Mechanism E, a bundled structure with action types in Type and a Markov outcome kernel; reason: analogies and comparisons range over all mechanisms of the environment, which needs one type of mechanisms
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Proposition 2, p. 19

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_97.hex_5f.Def_StratAnalogMech_Knowledge
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Proposition 2** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Proposition 2, p. 19). If `X` and `X'` are strategically analogous, then `X`
admits dominant strategies for all agents if and only if `X'` does. -/
theorem proposition_2 {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
    {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
    (X X' : Mechanism E) (hXX' : IsStratAnalogous X X') :
    AdmitsDominant X ↔ AdmitsDominant X' := by sorry

end StratAnalogMech
