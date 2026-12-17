-- Prove2me | Theorems.hex_78.hex_ea.Thm_MmsApsXos_theorem_2_1
-- name    : MmsApsXos.theorem_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:55.986504+00:00
-- url     : https://prove2.me/theorems/78ea0ecf-bb1b-53c0-94c7-19112982b22c
-- title:
--   APS/MMS < 40/11 for every XOS valuation
-- statement:
--   For every XOS valuation $v$ on a finite item set and every number $n\ge1$ of agents, $\mathrm{APS}(M,v,1/n)<\frac{40}{11}\,\mathrm{MMS}(M,v,1/n)$ whenever $\mathrm{MMS}(M,v,1/n)>0$.
--
--   Differences from the source:
--   - encoding: the ratio APS/MMS is less than 40/11 → 0 < MMS → APS < (40/11)·MMS; reason: the ratio is undefined when MMS = 0 (then APS = 0 as well); the inequality is the ratio statement on its domain
--   - encoding: every value of n → every n ≥ 1; reason: the entitlement 1/n requires a positive number of agents
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem 2.1, p. 10

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares

namespace MmsApsXos

/-- **Theorem 2.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem 2.1,
p. 10). For every XOS valuation and every number of agents `n`, the ratio between the APS and
the MMS is less than `40/11`.

**Formalization Note.** The ratio `APS/MMS` is undefined when `MMS(M, v, 1/n) = 0`; the statement
is `APS(M, v, 1/n) < (40/11)·MMS(M, v, 1/n)` whenever `MMS > 0`. Agents are counted from `n = 1`;
items are `Fin m`, any `m`. -/
theorem theorem_2_1 (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (v : Finset (Fin m) → ℝ)
    (hv : DSICHardRev.IsXOS v) (hmms : 0 < LittleCharity.MMS.mms v n Finset.univ) :
    AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) v Finset.univ <
      40 / 11 * LittleCharity.MMS.mms v n Finset.univ := by sorry

end MmsApsXos
