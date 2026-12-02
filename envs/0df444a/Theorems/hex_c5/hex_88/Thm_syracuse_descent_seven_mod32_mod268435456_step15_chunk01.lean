-- Prove2me | Theorems.hex_c5.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_step15_chunk01
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_chunk01
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:12:19.17115+00:00
-- url     : https://prove2.me/theorems/c5881df1-ffe3-5663-838e-66d507ed135b
-- title:
--   Syracuse 15-step descent on chunk 1 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in chunk 1 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_fe.Def_syracuseSevenMod32New28Step14Chunk01Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_chunk01 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Chunk01Classes) :
    syracuseStep^[15] n < n := by sorry
