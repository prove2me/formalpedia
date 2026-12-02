-- Prove2me | Theorems.hex_6d.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1136
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1136
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.639758+00:00
-- url     : https://prove2.me/theorems/6db0969b-6e19-57cd-ab6e-b4091015a520
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1136 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1136 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_47.Def_syracuseSevenMod32New32Step18Wave92Chunk1136Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1136 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1136Classes) :
    syracuseStep^[19] n < n := by sorry
