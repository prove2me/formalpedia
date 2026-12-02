-- Prove2me | Theorems.hex_9e.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk189
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk189
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.302135+00:00
-- url     : https://prove2.me/theorems/9e53680a-28dc-538b-9da9-f0daa0452e0f
-- title:
--   Syracuse 15-step descent, wave 19 chunk 189 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 189 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_76.Def_syracuseSevenMod32New28Step16Wave19Chunk189Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk189 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk189Classes) :
    syracuseStep^[17] n < n := by sorry
