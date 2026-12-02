-- Prove2me | Theorems.hex_bc.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk146
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk146
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.123461+00:00
-- url     : https://prove2.me/theorems/bcb75e6c-3357-4a93-a784-295d1a977582
-- title:
--   Syracuse 15-step descent, wave 17 chunk 146 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 146 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_47.hex_a7.Def_syracuseSevenMod32New28Step16Wave17Chunk146Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk146 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk146Classes) :
    syracuseStep^[17] n < n := by sorry
