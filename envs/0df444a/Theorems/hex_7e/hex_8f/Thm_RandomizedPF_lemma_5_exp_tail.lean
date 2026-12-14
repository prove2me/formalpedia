-- Prove2me | Theorems.hex_7e.hex_8f.Thm_RandomizedPF_lemma_5_exp_tail
-- name    : RandomizedPF.lemma_5_exp_tail
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.679653+00:00
-- url     : https://prove2.me/theorems/7e8f719a-668a-59dd-ba9c-e52db326c36b
-- title:
--   Lemma 5: $|\sum_{s\ge\kappa}x^s/s!|\le|x|^\kappa e^{|x|}/\kappa!$
-- statement:
--   For every $x\in\mathbb C$ and $\kappa\in\mathbb N$ (including $\kappa=0$), $\bigl|\sum_{s=\kappa}^\infty x^s/s!\bigr|\le\frac{|x|^\kappa}{\kappa!}\exp(|x|)$.
--
--   Differences from the source:
--
--   - encoding: Σ_{s=κ}^∞ x^s/s! → ∑' j : ℕ, x^(j+κ)/(j+κ)! (reindexed tail; summable); reason: same series
--   - encoding: |x| for x ∈ ℂ → ‖x‖; reason: complex modulus
-- source:
--   arXiv:1805.08385v2, Lemma 5, p. 11

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Lemma 5 ([17, Lemma F.2]), arXiv:1805.08385v2, p. 11, Eq. (44): for every `x ∈ ℂ` and
`κ ∈ ℕ`, `|∑_{s=κ}^{∞} x^s/s!| ≤ |x|^κ/κ! · exp(|x|)`. The tail is written `∑_{j ≥ 0} x^{j+κ}/(j+κ)!`. -/
theorem lemma_5_exp_tail (x : ℂ) (κ : ℕ) :
    ‖∑' j : ℕ, x ^ (j + κ) / ((j + κ)! : ℂ)‖ ≤ ‖x‖ ^ κ / (κ ! : ℝ) * Real.exp ‖x‖ := by sorry

end RandomizedPF
