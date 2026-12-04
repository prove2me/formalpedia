-- Prove2me | Theorems.hex_9e.hex_29.Thm_PiPower_convergent_greatest_prime_tendsto
-- name    : PiPower.convergent_greatest_prime_tendsto
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:16.135053+00:00
-- url     : https://prove2.me/theorems/9e29b40f-730f-534d-82b6-41c30361a23b
-- title:
--   Greatest prime factors of the convergent denominators of pi
-- statement:
--   The greatest prime factor of the denominator of the $k$-th regular continued-fraction convergent of $\pi$ tends to infinity as $k\to\infty$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L90-L95

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.convergent_greatest_prime_tendsto :
    Tendsto (fun k => (Real.pi.convergent k).den.maxPrimeFac) atTop atTop := by sorry
