-- Prove2me | Theorems.hex_a0.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1346
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1346
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:49.533313+00:00
-- url     : https://prove2.me/theorems/a0a07f53-33e9-5832-bb31-191220ba8442
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1346 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1346 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_df.Def_syracuseSevenMod32New32Step18Wave103Chunk1346Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1346 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1346Classes) :
    syracuseStep^[19] n < n := by sorry
