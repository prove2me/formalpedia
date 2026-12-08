-- Prove2me | Theorems.hex_b5.hex_6e.Thm_DIQKDCollective_critical_qber
-- name    : DIQKDCollective.critical_qber
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:04.346378+00:00
-- url     : https://prove2.me/theorems/b56e6261-ddcf-587d-ac92-85565b257b42
-- title:
--   Critical QBER 7.1% — the device-independent rate along $S=2\sqrt2(1-2Q)$ changes sign at $Q^*\in[0.0705,0.0715)$
-- statement:
--   Along the correlations $S=2\sqrt2(1-2Q)$, the device-independent key rate (2) with Eve's information given by the bound (3) is
--   $$r(Q)=1-h(Q)-F\big(2\sqrt2(1-2Q)\big).$$
--   There is a critical QBER $Q^*$ with $0.0705\le Q^*<0.0715$, i.e. $Q^*=7.1\%$ to one decimal of a percent, such that for $Q\in[0,1/2]$, $r(Q)>0$ when $Q<Q^*$ and $r(Q)<0$ when $Q>Q^*$.
--
--   Differences from the source:
--   - reading: "7.1% in the device-independent scenario (Fig. 1)" → a sign-change point Q* of r on [0, 1/2] with 0.0705 ≤ Q* < 0.0715; reason: 7.1% is a rounded value: the critical QBER rounded to one decimal of a percent. Numerically Q* ≈ 0.071492
--   - reading: the key rate (2) with χ(B1 : E) given by (3) → rDW Q S = 1 − h(Q) − F(S) at S = 2√2(1 − 2Q); reason: I(A0 : B1) = 1 − h(Q) (p. 2), and (3) bounds χ by F(S)
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Critical QBER 7.1% (p. 4, Fig. 1)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Critical QBER 7.1%** (p. 4, Fig. 1). Along the correlations `S = 2√2(1 − 2Q)`, the
device-independent rate `r(Q) = 1 − h(Q) − F(2√2(1 − 2Q))` (Eq. (2) with the bound (3)) is
positive below and negative above a critical QBER `Q*` with `0.0705 ≤ Q* < 0.0715`, i.e.
`Q* = 7.1%` to one decimal of a percent. -/
theorem critical_qber :
    ∃ Qstar : ℝ, 0.0705 ≤ Qstar ∧ Qstar < 0.0715 ∧
      (∀ Q ∈ Set.Icc (0 : ℝ) (1 / 2), Q < Qstar → 0 < rDW Q (2 * Real.sqrt 2 * (1 - 2 * Q))) ∧
      (∀ Q ∈ Set.Icc (0 : ℝ) (1 / 2), Qstar < Q → rDW Q (2 * Real.sqrt 2 * (1 - 2 * Q)) < 0) := by sorry

end DIQKDCollective
