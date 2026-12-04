-- Prove2me | Theorems.hex_77.hex_91.Thm_PiNormality_TaylorDenominator_log_product_le
-- name    : PiNormality.TaylorDenominator.log_product_le
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:25:17.396091+00:00
-- url     : https://prove2.me/theorems/7791c595-8412-5474-afc6-c9e1288484b8
-- title:
--   Logarithmic cost of the common Taylor denominators
-- statement:
--   For positive weights $w_i$ over a finite set of size $m$, nonnegative $F,H$ and positive $v$, let the factor for $i$ be the least common multiple up to $\lceil Fw_i/v\rceil_+-1$, raised to $\lfloor H/w_i\rfloor_+$. The logarithm of their product is at most $4HFm\log(2)/v$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchTaylorDenominator.lean#L74-L101

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator

theorem PiNormality.TaylorDenominator.log_product_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F v H : ℝ)
    (hF : 0 ≤ F) (hv : 0 < v) (hH : 0 ≤ H) (hw : ∀ i ∈ s, 0 < w i) :
    Real.log (∏ i ∈ s, (Nat.lcmUpto (⌈F * w i / v⌉₊ - 1) : ℝ) ^ ⌊H / w i⌋₊) ≤
      H * (logConstant * F * s.card / v) := by sorry
