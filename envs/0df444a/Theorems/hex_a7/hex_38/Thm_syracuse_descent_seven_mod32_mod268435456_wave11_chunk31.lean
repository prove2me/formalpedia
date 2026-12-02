-- Prove2me | Theorems.hex_a7.hex_38.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk31
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk31
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.879855+00:00
-- url     : https://prove2.me/theorems/a738fe08-b2af-5edc-b1e1-fcf8f1fd69b8
-- title:
--   Syracuse 15-step descent, wave 11 chunk 31 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 31 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_90.Def_syracuseSevenMod32New28Step16Wave11Chunk31Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk31 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk31Classes) :
    syracuseStep^[17] n < n := by sorry
