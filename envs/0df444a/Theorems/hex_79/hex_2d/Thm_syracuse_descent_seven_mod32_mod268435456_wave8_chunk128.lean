-- Prove2me | Theorems.hex_79.hex_2d.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk128
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk128
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:12.016687+00:00
-- url     : https://prove2.me/theorems/792d56fb-2020-5260-9cbd-ddfebd0cfcb1
-- title:
--   Syracuse 15-step descent, wave 8 chunk 128 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 128 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_90.Def_syracuseSevenMod32New28Step14Wave8Chunk128Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk128 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk128Classes) :
    syracuseStep^[15] n < n := by sorry
