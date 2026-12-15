-- Prove2me | Theorems.hex_92.hex_02.Thm_HuoTam2026_one_sub_wSecond
-- name    : HuoTam2026.one_sub_wSecond
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:43:45.987429+00:00
-- url     : https://prove2.me/theorems/9202ef75-a162-5a49-92fa-e16e0d46cbf5
-- title:
--   I - S is the weighted average of the I - Z_i* Z_i
-- statement:
--   I - S = sum_i w_i (I - Z_i* Z_i).
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Proof of Theorem 2.1

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem one_sub_wSecond {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    1 - wSecond w Z = ∑ i, (w i : ℂ) • (1 - (Z i)ᴴ * Z i) := by
  sorry

end HuoTam2026
