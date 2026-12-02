-- Prove2me | Theorems.hex_b7.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk109
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk109
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:34.67616+00:00
-- url     : https://prove2.me/theorems/b7340522-852d-4ef3-8930-26da06b6ade9
-- title:
--   Syracuse 15-step descent, wave 15 chunk 109 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 109 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c7.hex_ad.Def_syracuseSevenMod32New28Step16Wave15Chunk109Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk109 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk109Classes) :
    syracuseStep^[17] n < n := by sorry
