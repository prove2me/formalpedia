-- Prove2me | Theorems.hex_55.hex_f2.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk11
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk11
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:27.592151+00:00
-- url     : https://prove2.me/theorems/55f2eecd-3443-5155-be6f-08d50ca494e4
-- title:
--   Syracuse 15-step descent, wave 10 chunk 11 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 11 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e7.hex_fb.Def_syracuseSevenMod32New28Step16Wave10Chunk11Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk11 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk11Classes) :
    syracuseStep^[17] n < n := by sorry
