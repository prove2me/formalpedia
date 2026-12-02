-- Prove2me | Theorems.hex_ae.hex_68.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk137
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk137
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.890882+00:00
-- url     : https://prove2.me/theorems/ae68b7d0-db95-5852-a8f0-0ac11c5c8ad2
-- title:
--   Syracuse 15-step descent, wave 8 chunk 137 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 137 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2c.hex_2c.Def_syracuseSevenMod32New28Step14Wave8Chunk137Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk137 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk137Classes) :
    syracuseStep^[15] n < n := by sorry
