-- Prove2me | Theorems.hex_4d.hex_9e.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1125
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1125
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.517997+00:00
-- url     : https://prove2.me/theorems/4d9e5e8a-97cb-5d4a-ac52-d3800da209e5
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1125 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1125 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_26.hex_4e.Def_syracuseSevenMod32New32Step18Wave92Chunk1125Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1125 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1125Classes) :
    syracuseStep^[19] n < n := by sorry
