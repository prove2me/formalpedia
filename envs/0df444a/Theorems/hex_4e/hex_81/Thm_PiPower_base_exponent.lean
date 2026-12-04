-- Prove2me | Theorems.hex_4e.hex_81.Thm_PiPower_base_exponent
-- name    : PiPower.base_exponent
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:19.725314+00:00
-- url     : https://prove2.me/theorems/4e8131a5-0cab-5bdd-a9c0-20b7b16b1499
-- title:
--   The base-b irrationality exponent of pi is one
-- statement:
--   For every integer $b\ge2$, the supremum of the exponents $v$ such that $|\pi-p/b^n|\le (b^n)^{-v}$ for infinitely many $n$ and suitable integers $p$ equals $1$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L12-L14

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.base_exponent (b : ℕ) (hb : 2 ≤ b) :
    PiNormality.RestrictedExponent.exponent b Real.pi = 1 := by sorry
