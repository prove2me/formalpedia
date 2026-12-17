-- Prove2me | Theorems.hex_54.hex_59.Thm_StratAnalogMech_proposition_6
-- name    : StratAnalogMech.proposition_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:55.528371+00:00
-- url     : https://prove2.me/theorems/545996a2-20e3-50ca-b478-edad37cb1f56
-- title:
--   Proposition 6 — linear-score auctions form an analogous class; ratio-score auctions do not unless qualities are equal
-- statement:
--   For $N$ sellers with quality scores $q_i>0$ and any common fixed tie-breaking rule $\rho$: the linear family $\{L(\lambda):\lambda\in(0,1)\}$ is a class of strategically analogous mechanisms; and if the $q_i$ are not all equal, the ratio family $\{R(\lambda):\lambda\in(0,1)\}$ is not.
--
--   Differences from the source:
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - reading: 'a common fixed tie-breaking rule' selects the winner among the highest scorers → TieRule N: a choice of one seller from every nonempty set of highest scorers, shared by the family; the statement holds for every such rule; reason: the rule is fixed and common to all mechanisms of a family; quantifying over every rule covers whichever the designer fixes
--   - encoding: Y = {1,…,N} × ℝ; A^{R(λ)}_i = ℝ_{++}; min_j b_j → Y = Fin N × ℝ; bids {x : ℝ // 0 < x}; ⨅ j, b_j over Fin N; reason: the same sets; an infimum over the finite nonempty index set is the minimum
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Proposition 6, p. 25

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
import Definitions.hex_44.hex_13.Def_StratAnalogMech_Procurement

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Proposition 6** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Proposition 6, p. 25). The linear family `{L(λ) : λ ∈ (0,1)}` is a class of
strategically analogous mechanisms. However, unless the fixed quality scores `q_i` are all equal,
the ratio family `{R(λ) : λ ∈ (0,1)}` is not.

**Formalization Note.** `N` sellers, quality scores `q_i > 0`, and an arbitrary common fixed
tie-breaking rule `ρ` shared by the members of each family. -/
theorem proposition_6 (N : ℕ) (q : Fin N → ℝ) (hq : ∀ i, 0 < q i) (ρ : TieRule N) :
    IsStratAnalogousClass {X | ∃ lam : ℝ, lam ∈ Set.Ioo 0 1 ∧ X = linearScoreAuction q ρ lam} ∧
      ((∃ i j, q i ≠ q j) →
        ¬ IsStratAnalogousClass
          {X | ∃ lam : ℝ, lam ∈ Set.Ioo 0 1 ∧ X = ratioScoreAuction q ρ lam}) := by sorry

end StratAnalogMech
