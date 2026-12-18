-- Prove2me | Theorems.hex_7d.hex_11.Thm_EqualPay_lemma_4_10
-- name    : EqualPay.lemma_4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:53.180428+00:00
-- url     : https://prove2.me/theorems/7d11830b-3791-5186-a9ca-1b0c6c8df577
-- title:
--   Lemma 4.10 — a deterministic M-query demand algorithm is an (ℓ/4)-approximation on I^(G) for at most a (M+1)e^{−ℓ} fraction of G
-- statement:
--   For every integer $\ell\ge5$, $M\in\mathbb N$, every deterministic adaptive demand-query algorithm asking at most $M$ queries on every $I^{(G)}$ and on $I'$, and every valid demand-answer rule depending only on the prices and the demand set: the number of $\ell^2$-subsets $G$ on which the output's best-equilibrium profit is at least $(4/\ell)\,OPT_{unc}(I^{(G)})$ is at most $(M+1)e^{-\ell}\binom{\ell^7}{\ell^2}$ (unscaled instances; a non-contract output counts 0).
--
--   Differences from the source:
--   - reading: a deterministic algorithm with demand oracle access (ties unspecified) → demand answers chosen by a rule depending only on the price vector and the demand set (every such rule); reason: the proof transfers runs from I' to I^(G) through Lemma 4.4, which equates demand sets, not individual answers
--   - reading: achieving an (ℓ/4)-approximation → best-equilibrium profit of the output ≥ (4/ℓ) · OPT_unc(I^(G)); reason: Definition 5.1's best-equilibrium measure
--   - generalization: at most M demand queries on every instance → at most M queries on every I^(G) and on I'; reason: a weaker hypothesis; the proof uses the bound only on these instances
--   - generalization: the algorithm returns a contract → any output; a non-contract output is worth 0; reason: contract-valued algorithms are a special case with the same values
--   - encoding: probability over G uniform on the ℓ^2-subsets of A → number of such G divided by C(ℓ^7, ℓ^2) (counting form); reason: the uniform distribution on a finite set
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
--   - encoding: the instances I^(G), I' scaled by 1/ℓ^7 so that f ∈ [0,1] (p. 17) → the unscaled instances (f up to ℓ^7, costs 1/(2ℓ^3)); reason: the lemma's quantities (demand sets at the given prices, equilibria, ratios, the bounds ℓ^4/2 and 2ℓ^3) are those the paper computes unscaled
--   - encoding: agents 1..ℓ^7, T_i = {(i−1)ℓ^3+1, …, iℓ^3} → 0-based: action j ∈ Fin ℓ^10 belongs to agent ⌊j/ℓ^3⌋ ∈ Fin ℓ^7; reason: relabelling
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 4.10, p. 20

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_d9.hex_b6.Def_EqualPay_HardXOS
import Definitions.hex_fa.hex_b5.Def_EqualPay_QueryAlg

set_option autoImplicit false

namespace EqualPay

open Classical in
/-- **Lemma 4.10** (arXiv:2601.15478v2, p. 20). Let `Alg` be a deterministic algorithm which makes at most `M`
demand queries and no value queries. When `G` is uniform among the `ℓ^2`-subsets of `A`, the probability that
`Alg` achieves an `(ℓ/4)`-approximation to the optimal profit on `I^(G)` is at most `(M + 1) exp(−ℓ)`.

**Formalization Note** Counting form, on the unscaled instances (`ℓ ≥ 5`). `Alg` is a deterministic adaptive
demand-query algorithm (it knows the agents, the actions and the costs, which all `I^(G)` and `I'` share) asking at
most `M` queries on every `I^(G)` and on `I'`; demand ties are resolved by any rule depending on the prices and the
demand set. An `(ℓ/4)`-approximation is an output contract whose best equilibrium gives at least
`(4/ℓ)·OPT_unc(I^(G))` (a non-contract output counts `0`). -/
theorem lemma_4_10 (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (M : ℕ) (A : QueryAlg (ℓ ^ 7) (ℓ ^ 10)) (hdet : A.IsDeterministic)
    (σ : DemandRule (ℓ ^ 10)) (hσ : σ.IsValid)
    (hM : ∀ G ∈ HardXOS.subsets ℓ, A.QueriesAtMost σ (HardXOS.inst ℓ G) M)
    (hM' : A.QueriesAtMost σ (HardXOS.instPrime ℓ) M) :
    (((HardXOS.subsets ℓ).filter fun G =>
        (4 / (ℓ : ℝ)) * (HardXOS.inst ℓ G).OPTunc ≤
          expectedOut (queryRun A σ (HardXOS.inst ℓ G) (M + 1) []) (HardXOS.inst ℓ G).outValue).card : ℝ) ≤
      ((M : ℝ) + 1) * Real.exp (-(ℓ : ℝ)) * ((ℓ ^ 7).choose (ℓ ^ 2) : ℝ) := by sorry

end EqualPay
