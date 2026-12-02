-- Prove2me | Theorems.hex_79.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small01
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small01
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:34:48.551158+00:00
-- url     : https://prove2.me/theorems/79e3b293-acad-5e13-b235-847659ab8c21
-- title:
--   Syracuse 15-step descent on small chunk 1 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 1 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_64.Def_syracuseSevenMod32New28Step14Small01Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small01 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small01Classes) :
    syracuseStep^[15] n < n := by sorry
