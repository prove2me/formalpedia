-- Prove2me | Theorems.hex_74.hex_57.Thm_syracuse_descent_seven_mod32_mod268435456_step15_chunk05
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_chunk05
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:12:20.991384+00:00
-- url     : https://prove2.me/theorems/74572a1b-8154-50f3-92d8-eafee1d5792d
-- title:
--   Syracuse 15-step descent on chunk 5 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in chunk 5 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_9d.Def_syracuseSevenMod32New28Step14Chunk05Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_chunk05 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Chunk05Classes) :
    syracuseStep^[15] n < n := by sorry
