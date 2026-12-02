-- Prove2me | Theorems.hex_ba.hex_0d.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk16
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk16
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:28.053898+00:00
-- url     : https://prove2.me/theorems/ba0d8eea-4ae2-5fa0-89c3-bd930f0ce146
-- title:
--   Syracuse 15-step descent, wave 10 chunk 16 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 16 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_94.hex_e1.Def_syracuseSevenMod32New28Step16Wave10Chunk16Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk16 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk16Classes) :
    syracuseStep^[17] n < n := by sorry
