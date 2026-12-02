-- Prove2me | Theorems.hex_a1.hex_32.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk106
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk106
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.433086+00:00
-- url     : https://prove2.me/theorems/a1325f45-a2f9-5e4a-bde2-91e7a261eff9
-- title:
--   Syracuse 15-step descent, wave 15 chunk 106 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 106 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_a0.Def_syracuseSevenMod32New28Step16Wave15Chunk106Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk106 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk106Classes) :
    syracuseStep^[17] n < n := by sorry
