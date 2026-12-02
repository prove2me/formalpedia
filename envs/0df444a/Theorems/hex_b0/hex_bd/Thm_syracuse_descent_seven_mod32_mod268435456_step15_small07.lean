-- Prove2me | Theorems.hex_b0.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small07
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small07
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:36:01.148282+00:00
-- url     : https://prove2.me/theorems/b0bdf36c-8203-5aec-bb5a-e76b9cd0f366
-- title:
--   Syracuse 15-step descent on small chunk 7 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 7 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4b.hex_1b.Def_syracuseSevenMod32New28Step14Small07Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small07 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small07Classes) :
    syracuseStep^[15] n < n := by sorry
