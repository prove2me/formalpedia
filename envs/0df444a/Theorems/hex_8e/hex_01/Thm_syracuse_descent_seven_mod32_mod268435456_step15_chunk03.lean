-- Prove2me | Theorems.hex_8e.hex_01.Thm_syracuse_descent_seven_mod32_mod268435456_step15_chunk03
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_chunk03
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:12:19.29951+00:00
-- url     : https://prove2.me/theorems/8e017e3f-3a84-55aa-abf1-ff01027c5843
-- title:
--   Syracuse 15-step descent on chunk 3 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in chunk 3 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_47.Def_syracuseSevenMod32New28Step14Chunk03Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_chunk03 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Chunk03Classes) :
    syracuseStep^[15] n < n := by sorry
