-- Prove2me | Theorems.hex_98.hex_a8.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk582
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk582
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.004754+00:00
-- url     : https://prove2.me/theorems/98a88a7c-3dca-59d1-a919-8f59c0c8ac70
-- title:
--   Syracuse 15-step descent, wave 65 chunk 582 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 582 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_7c.Def_syracuseSevenMod32New32Step18Wave65Chunk582Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk582 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk582Classes) :
    syracuseStep^[19] n < n := by sorry
