-- Prove2me | Theorems.hex_b3.hex_1d.Thm_OAI_PiExponent_tendsto_choose_add_normalized
-- name    : OAI.PiExponent.tendsto_choose_add_normalized
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:55:36.13853+00:00
-- url     : https://prove2.me/theorems/b31dc37b-fcce-56eb-84a6-1e3caaf43317
-- title:
--   Asymptotic size of a shifted binomial coefficient
-- statement:
--   For fixed nonnegative integers $c,d$, $$\lim_{N\to\infty}\binom{N+c}{d}N^{-d}=1/d!.$$ Thus adding a fixed integer to the height preserves the leading coefficient.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/SimplexUnweighted.lean#L75-L90

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem OAI.PiExponent.tendsto_choose_add_normalized (d c : ℕ) :
    Tendsto (fun N : ℕ => ((N + c).choose d : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 (1 / (d.factorial : ℝ))) := by sorry
