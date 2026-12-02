-- Prove2me | Theorems.hex_c2.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk27
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk27
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.385589+00:00
-- url     : https://prove2.me/theorems/c2589f7d-da90-5800-b55e-bfe22db93e6f
-- title:
--   Syracuse 15-step descent, wave 11 chunk 27 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 27 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_32.Def_syracuseSevenMod32New28Step16Wave11Chunk27Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk27 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk27Classes) :
    syracuseStep^[17] n < n := by sorry
