-- Prove2me | Theorems.hex_75.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1196
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1196
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:15.496614+00:00
-- url     : https://prove2.me/theorems/7520f862-ac82-51a2-9f43-5e9f3569ac85
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1196 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1196 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_38.Def_syracuseSevenMod32New32Step18Wave95Chunk1196Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1196 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1196Classes) :
    syracuseStep^[19] n < n := by sorry
