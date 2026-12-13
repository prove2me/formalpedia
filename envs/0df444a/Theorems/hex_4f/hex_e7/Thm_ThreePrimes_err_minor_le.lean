-- Prove2me | Theorems.hex_4f.hex_e7.Thm_ThreePrimes_err_minor_le
-- name    : ThreePrimes.err_minor_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:57.718088+00:00
-- url     : https://prove2.me/theorems/4fe731ef-ada5-55dd-a7d4-8e6b52a42baa
-- title:
--   The minor-arc error is small (numerics)
-- statement:
--   For reals $\lambda \ge 10^5$, $P \ge \lambda^{12}/2$, $n, m > 0$ and $Q_2 \le n\lambda^2$,
--   $$\frac{173\lambda^3 n}{\sqrt P}\, mQ_2 \le \frac{mn^2}{192}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L306-L338

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.err_minor_le {lam n m P Q2 : ℝ} (hlam : 100000 ≤ lam) (hP : lam ^ 12 / 2 ≤ P)
    (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2) :
    173 * lam ^ 3 * n / Real.sqrt P * (m * Q2) ≤ m * n ^ 2 / 192 := by sorry
