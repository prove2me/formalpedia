-- Prove2me | Theorems.hex_8c.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk122
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk122
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:10.606751+00:00
-- url     : https://prove2.me/theorems/8cd5484b-cc7f-5cd4-9fb0-03d5b76da223
-- title:
--   Syracuse 15-step descent, wave 16 chunk 122 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 122 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_ca.Def_syracuseSevenMod32New28Step16Wave16Chunk122Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk122 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk122Classes) :
    syracuseStep^[17] n < n := by sorry
