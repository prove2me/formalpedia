-- Prove2me | Theorems.hex_91.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk146
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk146
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.104505+00:00
-- url     : https://prove2.me/theorems/91b44e07-dd01-5f30-b605-23ad1d716b96
-- title:
--   Syracuse 15-step descent, wave 9 chunk 146 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 146 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_85.hex_31.Def_syracuseSevenMod32New28Step14Wave9Chunk146Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk146 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk146Classes) :
    syracuseStep^[15] n < n := by sorry
