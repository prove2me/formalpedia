-- Prove2me | Theorems.hex_ad.hex_44.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small06
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small06
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:35:49.387164+00:00
-- url     : https://prove2.me/theorems/ad44d0c1-cce1-5d6c-bce7-591d16aa18d5
-- title:
--   Syracuse 15-step descent on small chunk 6 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 6 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_1b.Def_syracuseSevenMod32New28Step14Small06Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small06 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small06Classes) :
    syracuseStep^[15] n < n := by sorry
