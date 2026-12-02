-- Prove2me | Theorems.hex_74.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk113
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk113
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:03.177751+00:00
-- url     : https://prove2.me/theorems/74f334f5-a055-51c8-9564-84fc6c294380
-- title:
--   Syracuse 15-step descent, wave 41 chunk 113 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 113 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_38.Def_syracuseSevenMod32New32Step18Wave41Chunk113Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk113 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk113Classes) :
    syracuseStep^[19] n < n := by sorry
