-- Prove2me | Theorems.hex_94.hex_2f.Thm_EqualPay_lemma_4_9
-- name    : EqualPay.lemma_4_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:35.816659+00:00
-- url     : https://prove2.me/theorems/942f7caf-0988-5cc2-823d-f6e928cc2912
-- title:
--   Lemma 4.9 (Probability of Alignment, corrected: 'is' → 'is at most') — a fixed contract is aligned for at most an e^{−ℓ} fraction of G
-- statement:
--   For every integer $\ell\ge5$ and every contract $\alpha$, the number of $\ell^2$-subsets $G$ for which $\alpha$ is aligned is at most $e^{-\ell}\binom{\ell^7}{\ell^2}$.
--
--   Differences from the source:
--   - correction: the probability that α is aligned is exp(−ℓ) → is at most exp(−ℓ); reason: typo: the proof concludes 'at most exp(−ℓ)', and the probability is 0 when Σα > 1; the equality is false in general (e.g. α = 0 is never aligned). Excluded: nothing
--   - encoding: probability over G uniform on the ℓ^2-subsets of A → number of such G divided by C(ℓ^7, ℓ^2) (counting form); reason: the uniform distribution on a finite set
--   - encoding: agents 1..ℓ^7, T_i = {(i−1)ℓ^3+1, …, iℓ^3} → 0-based: action j ∈ Fin ℓ^10 belongs to agent ⌊j/ℓ^3⌋ ∈ Fin ℓ^7; reason: relabelling
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 4.9, p. 20

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_d9.hex_b6.Def_EqualPay_HardXOS

set_option autoImplicit false

namespace EqualPay

open Classical in
/-- **Lemma 4.9** (Probability of Alignment; arXiv:2601.15478v2, p. 20). Fix a contract `α` and let `G` be uniform
over the `ℓ^2`-subsets of `A`. Then the probability that `α` is aligned with respect to `G` is at most `exp(−ℓ)`.

**Formalization Note** The printed "is `exp(−ℓ)`" is read as "is at most `exp(−ℓ)`", the proof's conclusion
(declared typo). Counting form; `ℓ ≥ 5`; `α ∈ [0,1]^A`. -/
theorem lemma_4_9 (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (α : Fin (ℓ ^ 7) → ℝ) (hα : IsContract α) :
    (((HardXOS.subsets ℓ).filter fun G => HardXOS.IsAligned ℓ α G).card : ℝ) ≤
      Real.exp (-(ℓ : ℝ)) * ((ℓ ^ 7).choose (ℓ ^ 2) : ℝ) := by sorry

end EqualPay
