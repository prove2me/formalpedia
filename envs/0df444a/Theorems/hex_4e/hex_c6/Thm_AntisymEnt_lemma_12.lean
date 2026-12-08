-- Prove2me | Theorems.hex_4e.hex_c6.Thm_AntisymEnt_lemma_12
-- name    : AntisymEnt.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:10.59569+00:00
-- url     : https://prove2.me/theorems/4ec6d998-4abc-51f3-b284-b4df0605a480
-- title:
--   Lemma 12 — $\zeta_n\le(3/4)^n$, hence $E_F(\alpha_d^{\otimes n})\ge n\log_2\frac43$
-- statement:
--   For every $n$, $\zeta_n\le(3/4)^n$ ($\zeta_n$ the value of the LP (18)); hence for every $d\ge2$ and every $n$,
--   $$E_F(\alpha_d^{\otimes n})\ge n\log_2\tfrac43 .$$
--
--   Differences from the source:
--   - reading: d unrestricted in "hence E_F(α_d^{⊗n}) ≥ n log₂ 4/3" → every d ≥ 2; reason: the consequence goes through Corollary 11, stated for every d ≥ 2
--   - encoding: n copies, n ≥ 1 → every n : ℕ; reason: n = 0 is the trivial one-dimensional case, where both sides are equal; no case of the paper changes
--   - encoding: E_F as a minimum over ensembles (Eq. (7)) → infimum over finite pure-state ensembles in [0, ∞]; reason: the minimum is attained, so the infimum is the same number
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 12, p. 12

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_45.hex_84.Def_AntisymEnt_Relaxation

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 12** (arXiv:0910.4151v5, p. 12). `ζ_n ≤ (3/4)^n` for every `n`, hence
`E_F(α_d^{⊗n}) ≥ n log₂(4/3)` for every `d ≥ 2` and `n`. -/
theorem lemma_12 :
    (∀ n : ℕ, zetaN n ≤ (3 / 4 : ℝ) ^ n) ∧
    (∀ d n : ℕ, 2 ≤ d →
      ENNReal.ofReal ((n : ℝ) * Real.logb 2 (4 / 3)) ≤ entFormation (bipPow (alphaState d) n)) := by sorry

end AntisymEnt
