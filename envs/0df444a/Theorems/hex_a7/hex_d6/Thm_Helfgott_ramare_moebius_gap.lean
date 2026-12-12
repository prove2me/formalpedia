-- Prove2me | Theorems.hex_a7.hex_d6.Thm_Helfgott_ramare_moebius_gap
-- name    : Helfgott.ramare_moebius_gap
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-12T04:59:23.53703+00:00
-- url     : https://prove2.me/theorems/a7d63ae6-3a2b-5c12-9f06-3f21c288983b
-- title:
--   Ramb 2013 Cor 1.4: |sum mu(n)/n| <= 0.03/log x (gap)
-- statement:
--   Ramar\'s explicit estimate $|\sum_{n\le x}\mu(n)/n|\le 0.03/\log x$ for $x\ge 11815$, proved by Helfgott from Platt\'s verification of GRH up to $10^8$ (formalization of mobius003.tex, Garald1/RSBounds). This is the kernel gap.
-- source:
--   O. Ramaré, Acta Arith. 157 (2013), Cor. 1.4; Helfgott RSBounds Prelim/RamareMoebius.lean.

import Mathlib

open Finset
open scoped ArithmeticFunction.Moebius

namespace Helfgott

theorem ramare_moebius_gap (x : ℝ) (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry

end Helfgott
