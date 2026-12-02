-- Prove2me | Theorems.hex_93.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk136
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk136
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.573036+00:00
-- url     : https://prove2.me/theorems/93645c29-7605-544b-b1bd-e61f4a6cea35
-- title:
--   Syracuse 15-step descent, wave 8 chunk 136 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 136 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_04.hex_e1.Def_syracuseSevenMod32New28Step14Wave8Chunk136Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk136 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk136Classes) :
    syracuseStep^[15] n < n := by sorry
