-- Prove2me | Theorems.hex_bb.hex_6e.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk43
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk43
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:48.557822+00:00
-- url     : https://prove2.me/theorems/bb6e17a7-2a89-5cca-b398-cc7a266a7669
-- title:
--   Syracuse 15-step descent, wave 12 chunk 43 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 43 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_b8.Def_syracuseSevenMod32New28Step16Wave12Chunk43Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk43 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk43Classes) :
    syracuseStep^[17] n < n := by sorry
