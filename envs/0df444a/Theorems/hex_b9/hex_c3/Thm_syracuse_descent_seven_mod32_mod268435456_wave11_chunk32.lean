-- Prove2me | Theorems.hex_b9.hex_c3.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk32
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk32
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:18.882758+00:00
-- url     : https://prove2.me/theorems/b9c35643-e34b-43dd-9758-6e7c9ade9181
-- title:
--   Syracuse 15-step descent, wave 11 chunk 32 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 32 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_8a.Def_syracuseSevenMod32New28Step16Wave11Chunk32Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk32 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk32Classes) :
    syracuseStep^[17] n < n := by sorry
