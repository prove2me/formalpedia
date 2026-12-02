-- Prove2me | Theorems.hex_76.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk148
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk148
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.282803+00:00
-- url     : https://prove2.me/theorems/767cfb8b-4a0c-5ad3-bf3d-33e81bced2e3
-- title:
--   Syracuse 15-step descent, wave 9 chunk 148 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 148 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_05.Def_syracuseSevenMod32New28Step14Wave9Chunk148Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk148 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk148Classes) :
    syracuseStep^[15] n < n := by sorry
