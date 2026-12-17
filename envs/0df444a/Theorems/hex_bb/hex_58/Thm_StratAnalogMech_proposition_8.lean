-- Prove2me | Theorems.hex_bb.hex_58.Thm_StratAnalogMech_proposition_8
-- name    : StratAnalogMech.proposition_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:21.165278+00:00
-- url     : https://prove2.me/theorems/bb582992-7978-505d-8a92-830a10e05136
-- title:
--   Proposition 8 — reserves, positive entry costs and linear scores are rules-analogous; induced payoff analogies for reserves and linear scores only
-- statement:
--   (i) $\{1\mathrm{PA}(r):r\ge0\}$, (ii) $\{1\mathrm{EC}(c):c>0\}$ (single-item environment, $N\ge2$) and (iii) $\{L(\lambda):\lambda\in(0,1)\}$ (procurement environment with any number $N$ of sellers, any $q_i>0$ and any common tie-breaking rule) are classes of rules-analogous mechanisms. For $N\ge2$ and reserves $r,r'\ge0$ the constructed maps $\alpha^r_i(a_i)=a_i+(r'-r)$ ($\emptyset\mapsto\emptyset$), $\gamma^r(w,p)=(w,(p_i+(r'-r)\mathbf 1\{w=i\})_i)$ form a rules analogy, $\tau^r_i(t_i)=t_i-(r'-r)$ satisfies (4), and $1\mathrm{PA}(r),1\mathrm{PA}(r')$ are strategically analogous through $(\alpha^r,\tau^r)$; likewise, for every $N$, for linear scores with $d_i=(1/\lambda'-1/\lambda)q_i$, $\alpha^r_i(b_i)=b_i+d_i$, $\gamma^r(w,p)=(w,p+d_w)$, $\tau^r_i(c_i)=c_i-d_i$. For $N\ge2$ and distinct $c,c'>0$, $\alpha^r=\mathrm{id}$ and $\gamma^r(w,p)=(w,(p_i+(c'-c)\mathbf 1\{p_i>0\})_i)$ form a rules analogy from $1\mathrm{EC}(c)$ to $1\mathrm{EC}(c')$ but no profile of type bijections satisfies (4) (a bidder can enter and lose since $N\ge2$).
--
--   Differences from the source:
--   - encoding: Y = (I ∪ {∅}) × ℝ^I_+, bid spaces {∅} ∪ [a, ∞) → Y = (Unit ⊕ Fin N) × (Fin N → ℝ≥0), bids Bid a = Unit ⊕ Set.Ici a with ∅ = Sum.inl (); reason: Lean encoding of the same sets and σ-algebras
--   - encoding: γ^r : Y_X → Y_{X'} a bijection, measurable with measurable inverse → γ : Y → Y measurable with Set.BijOn γ Y_X Y_{X'} and a measurable inverse on Y_{X'}; reason: values off Y_X are irrelevant since each Φ(a) is carried by its support
--   - encoding: shifted payments p_i + (r'−r) and p_i + (c'−c) in ℝ_+ → Real.toNNReal of the shifted payment; reason: on attainable outcomes the shifted payment is nonnegative, so the truncation never acts there
--   - reading: 'the rules analogies constructed below induce the payoff analogies establishing strategic analogy in the main text' → the constructed (α^r, γ^r) satisfy (2), τ^r satisfies (4) on attainable outcomes, and the mechanisms are strategically analogous through (α^r, τ^r); reason: Definition 14 and the remark after it (p. 33): the induced set L_{α^r,τ^r} is the one establishing strategic analogy
--   - encoding: a_(k), the k-th highest participating bid, = floor if fewer than k participate; ties broken uniformly → kthBid k a b = max_{|S|=k} min_{i∈S} of the bid vector with nonparticipants at the floor; the winner is uniform over highestBidders (uniformOn); reason: bids are at least the floor, so the formula equals the k-th highest participating bid or the floor; same lottery
--   - reading: 'a common fixed tie-breaking rule' selects the winner among the highest scorers → TieRule N: a choice of one seller from every nonempty set of highest scorers, shared by the family; the statement holds for every such rule; reason: the rule is fixed and common to all mechanisms of a family; quantifying over every rule covers whichever the designer fixes
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - encoding: 'no type bijection can satisfy (4)' → ¬ ∃ τ : ∀ i, ℝ ≃ᵐ ℝ satisfying (4) on attainable outcomes; reason: footnote 2 makes every type bijection measurable with a measurable inverse, so these are the paper's type bijections
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Proposition 8, p. 33

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
import Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions
import Definitions.hex_44.hex_13.Def_StratAnalogMech_Procurement
import Definitions.hex_ef.hex_49.Def_StratAnalogMech_RulesMaps

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Proposition 8** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Proposition 8, p. 33). Each of the following is a class of rules-analogous
mechanisms: (i) `{1PA(r) : r ≥ 0}`; (ii) `{1EC(c) : c > 0}`; (iii) `{L(λ) : λ ∈ (0,1)}`. For
first-price auctions with reserves and linear-score auctions, the rules analogies constructed in
the proof induce the payoff analogies establishing strategic analogy in the main text. For
first-price auctions with distinct strictly positive entry costs, the constructed rules analogies
do not induce payoff analogies whenever a bidder can enter and lose.

**Formalization Note.** Example 3's environment with `N ≥ 2` bidders (so a bidder can always enter
and lose): `2 ≤ N` is a hypothesis of the four single-item clauses only; the procurement
environment (Section 5.2) has `N` sellers with no lower bound, scores `q_i > 0` and a common fixed
tie-breaking rule `ρ`, so its two clauses hold for every `N`. The constructed maps are those of pp. 33–34 (`shiftBid`,
`reserveOutcomeMap`, `typeShift`, `entryOutcomeMap`, `linearShift`, `procOutcomeMap`). "Induce
the payoff analogies establishing strategic analogy" is: the maps form a rules analogy (2), the
type maps satisfy (4) on attainable outcomes, and `X, X'` are strategically analogous through the
same `(α, τ)`. -/
theorem proposition_8 (N : ℕ) :
    -- (i) first-price auctions with reserves (Example 3's environment, `N ≥ 2`)
    (2 ≤ N → IsRulesAnalogousClass {X | ∃ r : ℝ, 0 ≤ r ∧ X = kPA N 1 r}) ∧
    -- (ii) first-price auctions with strictly positive entry costs (`N ≥ 2`)
    (2 ≤ N → IsRulesAnalogousClass {X | ∃ c : ℝ, 0 < c ∧ X = kEC N 1 c}) ∧
    -- (iii) linear-score auctions
    (∀ (q : Fin N → ℝ), (∀ i, 0 < q i) → ∀ ρ : TieRule N,
      IsRulesAnalogousClass {X | ∃ lam : ℝ, lam ∈ Set.Ioo 0 1 ∧ X = linearScoreAuction q ρ lam}) ∧
    -- reserves: the constructed rules analogy induces the strategic analogy
    (2 ≤ N → ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' →
      IsRulesAnalogyVia (kPA N 1 r) (kPA N 1 r') (fun _ => shiftBid r r')
          (reserveOutcomeMap (r' - r)) ∧
        OffsetsOutcomeMap (kPA N 1 r) (reserveOutcomeMap (r' - r))
          (fun _ => typeShift (r' - r)) ∧
        IsStratAnalogousVia (kPA N 1 r) (kPA N 1 r') (fun _ => shiftBid r r')
          (fun _ => typeShift (r' - r))) ∧
    -- linear scores: the constructed rules analogy induces the strategic analogy
    (∀ (q : Fin N → ℝ), (∀ i, 0 < q i) → ∀ (ρ : TieRule N) (lam lam' : ℝ),
      lam ∈ Set.Ioo 0 1 → lam' ∈ Set.Ioo 0 1 →
      IsRulesAnalogyVia (linearScoreAuction q ρ lam) (linearScoreAuction q ρ lam')
          (fun i => typeShift (-linearShift q lam lam' i))
          (procOutcomeMap (linearShift q lam lam')) ∧
        OffsetsOutcomeMap (linearScoreAuction q ρ lam) (procOutcomeMap (linearShift q lam lam'))
          (fun i => typeShift (linearShift q lam lam' i)) ∧
        IsStratAnalogousVia (linearScoreAuction q ρ lam) (linearScoreAuction q ρ lam')
          (fun i => typeShift (-linearShift q lam lam' i))
          (fun i => typeShift (linearShift q lam lam' i))) ∧
    -- distinct entry costs: the constructed rules analogy induces no payoff analogy
    (2 ≤ N → ∀ c c' : ℝ, 0 < c → 0 < c' → c ≠ c' →
      IsRulesAnalogyVia (kEC N 1 c) (kEC N 1 c') (fun _ => MeasurableEquiv.refl _)
          (entryOutcomeMap (c' - c)) ∧
        ¬ ∃ τ : ∀ i : Fin N, ℝ ≃ᵐ ℝ, OffsetsOutcomeMap (kEC N 1 c) (entryOutcomeMap (c' - c)) τ) := by sorry

end StratAnalogMech
