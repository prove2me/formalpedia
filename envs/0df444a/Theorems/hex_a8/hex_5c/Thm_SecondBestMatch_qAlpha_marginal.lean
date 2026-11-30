-- Prove2me | Theorems.hex_a8.hex_5c.Thm_SecondBestMatch_qAlpha_marginal
-- name    : SecondBestMatch.qAlpha_marginal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:07.867552+00:00
-- url     : https://prove2.me/theorems/a85c6768-1daf-5005-9980-2f02c91c4a01
-- title:
--   $q^\alpha$ is a lottery over $\mathcal F$ with edge marginals $\lambda^\alpha_e$
-- statement:
--   Fix an instance with priors on $[0,1]$, an injective tie-breaking rank, a multiplier $\alpha\ge0$ and a report profile $\boldsymbol t$. Let $\lambda^\alpha_e(\boldsymbol t)$ be the retention probability of the edge $e$ (zero unless $e\in M^*(\boldsymbol t)$) and let $q^\alpha(\boldsymbol t)$ retain each edge of $M^*(\boldsymbol t)$ independently with probability $\lambda^\alpha_e(\boldsymbol t)$, as in Eq. (3):
--   $$q^\alpha_M(\boldsymbol t)=\prod_{e\in M}\lambda^\alpha_e(\boldsymbol t)\prod_{e\in M^*(\boldsymbol t)\setminus M}\bigl(1-\lambda^\alpha_e(\boldsymbol t)\bigr)\quad(M\subseteq M^*(\boldsymbol t)),\qquad q^\alpha_M(\boldsymbol t)=0\ \text{otherwise}.$$
--   Then
--
--   1. $0\le\lambda^\alpha_e(\boldsymbol t)\le1$ for every edge $e$;
--   2. $q^\alpha(\boldsymbol t)$ is a probability distribution supported on $\mathcal F$: all weights are nonnegative, matchings outside $\mathcal F$ get weight $0$, and the weights over $\mathcal F$ sum to $1$;
--   3. the edge marginal of $q^\alpha$ at $e$ is the retention probability: $q^\alpha_e(\boldsymbol t)=\lambda^\alpha_e(\boldsymbol t)$.
--
--   Item 2 is the feasibility statement of Lemma 4.7 (every realization is a subset of $M^*(\boldsymbol t)\in\mathcal F$, hence feasible by downward closedness).
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724 (STOC 2027 submission #466, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/466.pdf), §4.3 p.16, Eq. (3) ('the analysis below uses only the resulting edge marginals') and Lemma 4.7

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_47.hex_bc.Def_SecondBestMatch_qAlpha
import Definitions.hex_5f.hex_fc.Def_SecondBestMatch_edgeProb

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch

/-- The rule `q^α` of Eq. (3) (§4.3, p.16) is a probability distribution over `ℱ` at every profile,
the retention probabilities lie in `[0, 1]`, and the edge marginal of `q^α` at `e` is `λ^α_e`. -/
theorem qAlpha_marginal {B S : Type*} [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (rank : Finset (B × S) → ℕ) (hrank : IsTieOrder m rank)
    (α : ℝ) (hα : 0 ≤ α) (t : Profile B S) :
    (∀ e, 0 ≤ retainProb m rank α e t ∧ retainProb m rank α e t ≤ 1) ∧
      (∀ M, 0 ≤ qAlpha m rank α t M) ∧
      (∀ M, M ∉ m.family → qAlpha m rank α t M = 0) ∧
      ∑ M ∈ m.family, qAlpha m rank α t M = 1 ∧
      ∀ e, edgeProb m (qAlpha m rank α) t e = retainProb m rank α e t := by sorry

end SecondBestMatch
