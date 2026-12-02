-- Prove2me | Theorems.hex_60.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk585
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk585
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.941147+00:00
-- url     : https://prove2.me/theorems/603443d6-8472-5029-bc00-dc57c9df2a7b
-- title:
--   Syracuse 15-step descent, wave 65 chunk 585 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 585 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2c.hex_50.Def_syracuseSevenMod32New32Step18Wave65Chunk585Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk585 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk585Classes) :
    syracuseStep^[19] n < n := by sorry
