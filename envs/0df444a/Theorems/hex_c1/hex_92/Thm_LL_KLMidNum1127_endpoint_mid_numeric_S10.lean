-- Prove2me | Theorems.hex_c1.hex_92.Thm_LL_KLMidNum1127_endpoint_mid_numeric_S10
-- name    : LL_KLMidNum1127.endpoint_mid_numeric_S10
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-28T11:42:24.614051+00:00
-- url     : https://prove2.me/theorems/c192f708-8d51-5a6e-8a04-171eb90a5c63
-- title:
--   The middle-range zero budget is below $10^{-5}$ on the rows $x_0=e^{58},e^{59},e^{60},e^{150}$
-- statement:
--   For every row of Table 2 with log index at least $58$, that is $x_0\in\{e^{58},e^{59},e^{60},e^{150}\}$, with $m$, $\delta$, $u=\delta/m$ and $X=x_0/(e^u(1+\delta))$ from the row, $F_{m,\delta}\,\frac{e^u+1}{(e^u-1)\delta^m}\,(3.061\cdot10^{10})^{-m}\,X^{-1/2}\le10^{-5}$.
-- source:
--   M. Kadiri and A. Lumley, arXiv:1407.7902v1, displays (2.21), (2.28) on page 5 and (2.47) on page 7, Lemma 3.1 on page 10, Table 2 on page 13.

import Mathlib
import Definitions.hex_75.hex_44.Def_LL_KLMidNum1127_evenBase
import Definitions.hex_cf.hex_35.Def_LL_KLMidNum1127_PrintedRow
import Definitions.hex_ad.hex_66.Def_LL_KLMidNum1127_PrintedRow_threshold
import Definitions.hex_97.hex_1c.Def_LL_KLMidNum1127_PrintedRow_deltaQ
import Definitions.hex_81.hex_b1.Def_LL_KLMidNum1127_PrintedRow_uQ
import Definitions.hex_92.hex_32.Def_LL_KLMidNum1127_rowEndpointX
import Definitions.hex_1b.hex_d4.Def_LL_KLMidNum1127_tableTwo
import Definitions.hex_96.hex_c6.Def_LL_KLMidNum1127_weight
import Definitions.hex_72.hex_d3.Def_LL_KLMidNum1127_higherFactor

open Real Set MeasureTheory

namespace LL_KLMidNum1127
theorem endpoint_mid_numeric_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) / ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) ≤ 1 / 100000 := by sorry
end LL_KLMidNum1127
