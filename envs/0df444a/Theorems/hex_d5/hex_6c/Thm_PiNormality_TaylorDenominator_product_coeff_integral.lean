-- Prove2me | Theorems.hex_d5.hex_6c.Thm_PiNormality_TaylorDenominator_product_coeff_integral
-- name    : PiNormality.TaylorDenominator.product_coeff_integral
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:26:58.413761+00:00
-- url     : https://prove2.me/theorems/d56c0118-79c8-508d-a1a9-94e93e9fe1ff
-- title:
--   Integral coefficients after clearing a product of truncated logarithms
-- statement:
--   For truncation orders $T_i$ and integers $0\le d_i\le e_i$, multiply the product of the truncated logarithms to powers $d_i$ by $\prod_i\operatorname{lcm}(1,\ldots,T_i-1)^{e_i}$. Each resulting coefficient is an integer.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchTaylorDenominator.lean#L103-L122

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator

theorem PiNormality.TaylorDenominator.product_coeff_integral {m : ℕ} (T e d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      (∏ i, PowerSeries.trunc (T i) (PowerSeries.log ℂ) ^ d i).coeff k ∈
      (Int.castRingHom ℂ).range := by sorry
