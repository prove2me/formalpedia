-- Prove2me | Theorems.hex_a9.hex_60.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk192
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk192
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.651655+00:00
-- url     : https://prove2.me/theorems/a9606725-7f46-5524-8306-a573a306f90c
-- title:
--   Syracuse 15-step descent, wave 19 chunk 192 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 192 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_16.Def_syracuseSevenMod32New28Step16Wave19Chunk192Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk192 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk192Classes) :
    syracuseStep^[17] n < n := by sorry
