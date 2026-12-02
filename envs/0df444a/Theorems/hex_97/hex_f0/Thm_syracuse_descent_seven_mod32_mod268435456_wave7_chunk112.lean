-- Prove2me | Theorems.hex_97.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk112
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk112
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.475853+00:00
-- url     : https://prove2.me/theorems/97f08cbe-7d0c-59e3-8325-f0a46a69b1ca
-- title:
--   Syracuse 15-step descent, wave 7 chunk 112 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 112 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_af.hex_a7.Def_syracuseSevenMod32New28Step14Wave7Chunk112Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk112 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk112Classes) :
    syracuseStep^[15] n < n := by sorry
