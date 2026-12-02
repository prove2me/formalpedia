-- Prove2me | Theorems.hex_92.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk124
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk124
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.518296+00:00
-- url     : https://prove2.me/theorems/92671f5b-4d75-595d-a55d-9d2a6ff29146
-- title:
--   Syracuse 15-step descent, wave 8 chunk 124 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 124 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_ed.Def_syracuseSevenMod32New28Step14Wave8Chunk124Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk124 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk124Classes) :
    syracuseStep^[15] n < n := by sorry
