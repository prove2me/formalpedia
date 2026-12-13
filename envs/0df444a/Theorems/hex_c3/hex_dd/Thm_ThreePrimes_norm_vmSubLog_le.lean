-- Prove2me | Theorems.hex_c3.hex_dd.Thm_ThreePrimes_norm_vmSubLog_le
-- name    : ThreePrimes.norm_vmSubLog_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:26.085356+00:00
-- url     : https://prove2.me/theorems/c3dd0298-2a69-5dd2-abb6-1bd40a580dca
-- title:
--   A pointwise bound for (Λ(n) − 1)(log n)^k
-- statement:
--   Let $v_k(n) = (\Lambda(n) - 1)(\log n)^k$ (`vmSubLog`). For $n \ge 1$, $|v_k(n)| \le (1 + \log n)^{k+1}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PNTSums.lean#L145-L157

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.norm_vmSubLog_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmSubLog k n‖ ≤ (1 + Real.log n) ^ (k + 1) := by sorry
