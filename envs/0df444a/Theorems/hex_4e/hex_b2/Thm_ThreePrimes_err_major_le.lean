-- Prove2me | Theorems.hex_4e.hex_b2.Thm_ThreePrimes_err_major_le
-- name    : ThreePrimes.err_major_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:01.514484+00:00
-- url     : https://prove2.me/theorems/4eb25cad-b231-5704-8063-89f926983d23
-- title:
--   The major-arc error is small (numerics)
-- statement:
--   For reals with $1 \le \lambda \le 2\ell$, $0 < P \le \lambda^{12}$, $C \ge 0$, $24 \cdot 384 \cdot C \cdot 2^{80} \le \lambda^6$, $1152\lambda^{60} \le n$, $n, m > 0$, $Q_2 \le n\lambda^2$ and $0 \le \delta \le 8(Cn/\ell^{80})P^4 + P\lambda$,
--   $$P^2 \cdot \tfrac32\delta(mQ_2 + mn) \le \frac{mn^2}{192}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L340-L400

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.err_major_le {lam ℓ n m P C δ Q2 : ℝ} (hlam1 : 1 ≤ lam) (hlam2ℓ : lam ≤ 2 * ℓ)
    (hP0 : 0 < P) (hPle : P ≤ lam ^ 12) (hC : 0 ≤ C) (hK6 : 24 * 384 * C * 2 ^ 80 ≤ lam ^ 6)
    (hpoly : 1152 * lam ^ 60 ≤ n) (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 8 * (C * n / ℓ ^ 80) * P ^ 4 + P * lam) :
    P ^ 2 * (3 / 2 * δ * (m * Q2 + m * n)) ≤ m * n ^ 2 / 192 := by sorry
