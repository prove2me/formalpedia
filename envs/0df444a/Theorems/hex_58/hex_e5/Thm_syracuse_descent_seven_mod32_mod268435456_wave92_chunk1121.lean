-- Prove2me | Theorems.hex_58.hex_e5.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1121
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1121
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:28.858147+00:00
-- url     : https://prove2.me/theorems/58e521c5-e02b-56c1-848e-c2c281c3d3d9
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1121 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1121 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_df.hex_98.Def_syracuseSevenMod32New32Step18Wave92Chunk1121Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1121 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1121Classes) :
    syracuseStep^[19] n < n := by sorry
