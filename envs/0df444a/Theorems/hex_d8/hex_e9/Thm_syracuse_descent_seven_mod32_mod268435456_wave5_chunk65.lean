-- Prove2me | Theorems.hex_d8.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk65
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk65
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.730629+00:00
-- url     : https://prove2.me/theorems/d8e9342e-ca0e-5a6b-9533-554d148a2a2f
-- title:
--   Syracuse 15-step descent, wave 5 chunk 65 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 65 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_5e.Def_syracuseSevenMod32New28Step14Wave5Chunk65Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk65 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk65Classes) :
    syracuseStep^[15] n < n := by sorry
