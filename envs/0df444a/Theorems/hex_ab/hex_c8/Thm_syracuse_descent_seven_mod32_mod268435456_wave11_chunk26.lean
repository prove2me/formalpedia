-- Prove2me | Theorems.hex_ab.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk26
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk26
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.312688+00:00
-- url     : https://prove2.me/theorems/abc84f76-5027-5ddf-98fe-07b327196462
-- title:
--   Syracuse 15-step descent, wave 11 chunk 26 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 26 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b8.hex_18.Def_syracuseSevenMod32New28Step16Wave11Chunk26Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk26 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk26Classes) :
    syracuseStep^[17] n < n := by sorry
