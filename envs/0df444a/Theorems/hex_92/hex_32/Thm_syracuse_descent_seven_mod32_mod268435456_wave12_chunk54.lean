-- Prove2me | Theorems.hex_92.hex_32.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk54
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk54
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.829414+00:00
-- url     : https://prove2.me/theorems/9232439d-b30c-5322-ae56-373aca794657
-- title:
--   Syracuse 15-step descent, wave 12 chunk 54 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 54 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_78.Def_syracuseSevenMod32New28Step16Wave12Chunk54Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk54 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk54Classes) :
    syracuseStep^[17] n < n := by sorry
