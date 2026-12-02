-- Prove2me | Theorems.hex_6f.hex_56.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk02
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk02
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:25.826205+00:00
-- url     : https://prove2.me/theorems/6f56ed72-9955-5cad-a586-a4a51c33a55e
-- title:
--   Syracuse 15-step descent, wave 10 chunk 2 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 2 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_90.Def_syracuseSevenMod32New28Step16Wave10Chunk02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk02 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk02Classes) :
    syracuseStep^[17] n < n := by sorry
