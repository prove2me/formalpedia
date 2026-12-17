-- Prove2me | Theorems.hex_a8.hex_a1.Thm_StratAnalogMech_proposition_5
-- name    : StratAnalogMech.proposition_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:03.511209+00:00
-- url     : https://prove2.me/theorems/a8a1ef81-eb4e-53d8-8005-9d6eca56055a
-- title:
--   Proposition 5 — no analogous class containing a standard payment-regular auction is revenue-optimal for every symmetric IPV prior
-- statement:
--   In the single-item environment with $N\ge2$ bidders, let $C$ be a strategically analogous class of symmetric mechanisms (standard Borel action spaces), each offering every bidder a nonparticipation action. If $C$ contains a standard, payment-regular auction, then it is not the case that for every symmetric IPV prior $F^N$ (with $F$ absolutely continuous, support $[\underline v,\bar v]$, $0\le\underline v<\bar v<\infty$, density positive a.e. on $(\underline v,\bar v)$) some mechanism in $C$ attains optimal revenue in symmetric equilibrium.
--
--   Differences from the source:
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - encoding: a standard auction has A_i = [a, ∞) ∪ {∅} (Definition 10) → IsStandardAuction X: measurable bijections e_i : A_i ≃ᵐ Bid a identify the action spaces with the common bid space; (i)–(iii) are stated in these coordinates; reason: every literal standard auction is an instance (e = id) and every instance is isomorphic to one; strategic equivalence and analogy are invariant under such relabelling
--   - reading: 'the vector of expected payments is nonnegative and symmetric' (Definition 10(iii)) → each payment p_i is integrable under Φ(b) and ∫ p_i dΦ(b∘π) = ∫ p_{π i} dΦ(b) for every permutation π; reason: a vector of expected payments is a vector of real numbers; nonnegativity is automatic since payments lie in ℝ_+
--   - reading: 'symmetric mechanisms' (not formally defined in the paper) → IsSymmetric: a common action space (via measurable identifications) with allocation probabilities and expected payments equivariant under bidder permutations; reason: in this environment utilities depend on an outcome lottery only through allocation probability and expected payment; this is the symmetry notion of Definition 10(iii)
--   - reading: 'attaining optimal revenue in symmetric equilibrium': highest expected revenue among mechanisms with a nonparticipation action → a symmetric BNE (one strategy for all bidders) whose expected revenue (an ℝ≥0∞ lower integral) is at least that of every BNE of every mechanism with standard Borel action spaces and a nonparticipation action for every bidder; reason: footnote 2 makes action spaces standard Borel; payments are nonnegative so expected revenue is a well-defined lower integral
--   - encoding: symmetric IPV prior F with the stated regularity → ipvPrior N F (law F^N, interim beliefs F^{N−1}) with IsAdmissibleMarginal F lo hi: F ≪ Lebesgue, F([lo,hi]ᶜ) = 0, 0 ≤ lo < hi, dF/dλ > 0 a.e. on (lo,hi); reason: independence gives the interim beliefs; F([lo,hi]) = 1 with a positive density a.e. on (lo,hi) is support [lo,hi]
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Proposition 5, p. 23

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
import Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Proposition 5** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Proposition 5, p. 23). Let `C` be a strategically analogous class of
symmetric mechanisms, each offering every bidder a nonparticipation action. If `C` contains a
standard, payment-regular auction, then it cannot contain mechanisms attaining optimal revenue in
symmetric equilibrium for every symmetric IPV prior.

**Formalization Note.** Example 3's environment with `N ≥ 2` bidders. Action spaces are standard
Borel (footnote 2). A symmetric IPV prior is `ipvPrior N F` for an admissible marginal `F`
(`IsAdmissibleMarginal F lo hi`). The conclusion is the negation of
"for every admissible `F` some member of `C` attains optimal revenue in symmetric equilibrium". -/
theorem proposition_5 (N : ℕ) (hN : 2 ≤ N) (C : Set (Mechanism (auctionEnv N)))
    (hC : IsStratAnalogousClass C)
    (hsym : ∀ X ∈ C, IsSymmetric X ∧ HasNonparticipation X ∧ ∀ i, StandardBorelSpace (X.A i))
    (hstd : ∃ X ∈ C, IsStandardPaymentRegular X) :
    ¬ ∀ (F : Measure ℝ) (hF : IsProbabilityMeasure F) (lo hi : ℝ), IsAdmissibleMarginal F lo hi →
        ∃ X ∈ C, AttainsOptimalRevenueSym X (@ipvPrior N F hF) := by sorry

end StratAnalogMech
