-- Prove2me | Theorems.hex_c1.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk115
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk115
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.400538+00:00
-- url     : https://prove2.me/theorems/c145f482-dd39-5cf6-a07f-ed6bb11b7a00
-- title:
--   Syracuse 15-step descent, wave 7 chunk 115 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 115 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_f7.Def_syracuseSevenMod32New28Step14Wave7Chunk115Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk115 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk115Classes) :
    syracuseStep^[15] n < n := by sorry
