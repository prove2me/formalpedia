-- Prove2me | Theorems.hex_be.hex_bb.Thm_PiPower_smooth_bound
-- name    : PiPower.smooth_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:06.282637+00:00
-- url     : https://prove2.me/theorems/bebbf915-d5a3-57ab-bfed-fe769c6066d6
-- title:
--   Approximation of pi by finitely generated denominators
-- statement:
--   Fix a finite set $S$ of integers at least two and $\varepsilon>0$. Every sufficiently large product $q=\prod_{r\in S}r^{e_r}$ with nonnegative integral exponents satisfies $|\pi-p/q|>q^{-(1+\varepsilon)}$ for all integers $p$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L21-L25

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.smooth_bound (S : Finset ℕ) (hS : ∀ r ∈ S, 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (∃ e : ℕ → ℕ, q = ∏ r ∈ S, r ^ e r) →
      ∀ p : ℤ, (q : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / q| := by sorry
