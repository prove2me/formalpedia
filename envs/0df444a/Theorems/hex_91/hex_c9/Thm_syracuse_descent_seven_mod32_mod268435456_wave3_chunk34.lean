-- Prove2me | Theorems.hex_91.hex_c9.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk34
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk34
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.402874+00:00
-- url     : https://prove2.me/theorems/91c94e57-6b45-5dba-81c3-24543556252b
-- title:
--   Syracuse 15-step descent, wave 3 chunk 34 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 34 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_19.Def_syracuseSevenMod32New28Step14Wave3Chunk34Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk34 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk34Classes) :
    syracuseStep^[15] n < n := by sorry
