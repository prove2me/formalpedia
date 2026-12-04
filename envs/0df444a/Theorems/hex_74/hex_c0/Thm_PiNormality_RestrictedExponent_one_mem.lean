-- Prove2me | Theorems.hex_74.hex_c0.Thm_PiNormality_RestrictedExponent_one_mem
-- name    : PiNormality.RestrictedExponent.one_mem
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:33:23.66983+00:00
-- url     : https://prove2.me/theorems/74c05e00-d27a-5e26-85a7-7e88b42b923d
-- title:
--   The rounding lower bound for the restricted exponent
-- statement:
--   For every real $x$ and positive integer $b$, the exponent $1$ belongs to the set of exponents achieved at infinitely many powers of $b$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedExponent.lean#L17-L32

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.RestrictedExponent

theorem PiNormality.RestrictedExponent.one_mem {b : ℕ} (hb : 0 < b) (x : ℝ) : 1 ∈ approximationExponents b x := by sorry
