-- Prove2me | Theorems.hex_5a.hex_93.Thm_StratAnalogMech_proposition_4
-- name    : StratAnalogMech.proposition_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:39.414552+00:00
-- url     : https://prove2.me/theorems/5a9319e6-fada-5d75-8075-3057da107c1d
-- title:
--   Proposition 4 — positive entry costs form an analogous class; adding zero entry cost breaks it
-- statement:
--   In the single-item environment with $N\ge2$ bidders and $k\in\{1,\dots,N\}$, $\{k\mathrm{EC}(c):c>0\}$ is a class of strategically analogous mechanisms, while $\{k\mathrm{EC}(c):c\ge0\}$ is not.
--
--   Differences from the source:
--   - encoding: Y = (I ∪ {∅}) × ℝ^I_+, bid spaces {∅} ∪ [a, ∞) → Y = (Unit ⊕ Fin N) × (Fin N → ℝ≥0), bids Bid a = Unit ⊕ Set.Ici a with ∅ = Sum.inl (); reason: Lean encoding of the same sets and σ-algebras
--   - encoding: a_(k), the k-th highest participating bid, = floor if fewer than k participate; ties broken uniformly → kthBid k a b = max_{|S|=k} min_{i∈S} of the bid vector with nonparticipants at the floor; the winner is uniform over highestBidders (uniformOn); reason: bids are at least the floor, so the formula equals the k-th highest participating bid or the floor; same lottery
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Proposition 4, p. 22

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
import Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Proposition 4** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Proposition 4, p. 22). The family `{kEC(c) : c > 0}` is a class of
strategically analogous mechanisms; the family `{kEC(c) : c ≥ 0}` is not.

**Formalization Note.** Example 3's environment with `N ≥ 2` bidders; `k ∈ {1, …, N}`. -/
theorem proposition_4 (N : ℕ) (hN : 2 ≤ N) (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    IsStratAnalogousClass {X | ∃ c : ℝ, 0 < c ∧ X = kEC N k c} ∧
      ¬ IsStratAnalogousClass {X | ∃ c : ℝ, 0 ≤ c ∧ X = kEC N k c} := by sorry

end StratAnalogMech
