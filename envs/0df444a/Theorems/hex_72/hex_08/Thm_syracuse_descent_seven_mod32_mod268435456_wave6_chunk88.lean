-- Prove2me | Theorems.hex_72.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk88
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk88
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:17.19402+00:00
-- url     : https://prove2.me/theorems/72088505-bbc3-521f-8b54-7119e89ceeee
-- title:
--   Syracuse 15-step descent, wave 6 chunk 88 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 88 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_20.Def_syracuseSevenMod32New28Step14Wave6Chunk88Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk88 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk88Classes) :
    syracuseStep^[15] n < n := by sorry
