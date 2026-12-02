-- Prove2me | Theorems.hex_cc.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk64
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk64
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:33.55257+00:00
-- url     : https://prove2.me/theorems/cc5e26af-6e52-5d94-9179-10fc33702901
-- title:
--   Syracuse 15-step descent, wave 13 chunk 64 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 64 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c7.hex_e8.Def_syracuseSevenMod32New28Step16Wave13Chunk64Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk64 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk64Classes) :
    syracuseStep^[17] n < n := by sorry
