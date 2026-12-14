-- Prove2me | Theorems.hex_75.hex_e6.Thm_GaspariniIacopetta2026_cost_change_of_variables
-- name    : GaspariniIacopetta2026.cost_change_of_variables
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:38.329607+00:00
-- url     : https://prove2.me/theorems/75e6ebc6-5e4a-5406-accf-326ce69aac9f
-- title:
--   Proposition 2, part 1: the cost in the variables x_t is (a/q^(1+alpha)) phi(x)
-- statement:
--   With eta = q (1 - e^(-x)), q > 0, x > 0: a eta^(-alpha)/(q - eta) = (a/q^(1+alpha)) phi(x).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 2, part 1

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem cost_change_of_variables (al a q x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    a * (q * (1 - Real.exp (-x))) ^ (-al) / (q - q * (1 - Real.exp (-x)))
      = a / q ^ (1 + al) * phi al x := by
  sorry

end GaspariniIacopetta2026
