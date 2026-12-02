-- Prove2me | Theorems.hex_a5.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_step15_chunk04
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_chunk04
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:12:19.869166+00:00
-- url     : https://prove2.me/theorems/a537741b-71c0-54b5-b741-9a51c7f5fba4
-- title:
--   Syracuse 15-step descent on chunk 4 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in chunk 4 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f9.hex_9b.Def_syracuseSevenMod32New28Step14Chunk04Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_chunk04 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Chunk04Classes) :
    syracuseStep^[15] n < n := by sorry
