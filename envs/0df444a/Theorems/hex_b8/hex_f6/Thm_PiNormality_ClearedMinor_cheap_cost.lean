-- Prove2me | Theorems.hex_b8.hex_f6.Thm_PiNormality_ClearedMinor_cheap_cost
-- name    : PiNormality.ClearedMinor.cheap_cost
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:24:00.945547+00:00
-- url     : https://prove2.me/theorems/b8f6e4a3-790b-5af4-8351-61140523aa26
-- title:
--   A lower bound for the cost of an expensive label
-- statement:
--   Write each denominator as $q_i=b^{n_i}$, with $b\ge2$. If a label lies outside the low-weight set of budget $U$ at height $H$, and each rounded logarithmic weight is at least $w_{\min}>0$, then its integral base-$b$ cost is at least $\lceil(U-H/w_{\min})/\log b\rceil_+$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedMinor.lean#L251-L280

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedMinor

theorem PiNormality.ClearedMinor.cheap_cost {m K : ℕ} {w0 H U wmin : ℝ} (b : ℕ) (hb : 2 ≤ b)
    (n q : Fin m → ℕ) (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i)
    (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (t : Label K (logWeights q) w0 H) (ht : t ∉ cheap K (logWeights q) w0 H U) :
    ⌈(U - H / wmin) / Real.log b⌉₊ ≤ labelCost n t := by sorry
