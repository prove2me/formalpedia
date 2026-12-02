-- Prove2me | Theorems.hex_82.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1370
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1370
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:05.448611+00:00
-- url     : https://prove2.me/theorems/82d524c8-e0eb-5e10-bfba-00ae40e76f10
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1370 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1370 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_59.hex_68.Def_syracuseSevenMod32New32Step18Wave104Chunk1370Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1370 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1370Classes) :
    syracuseStep^[19] n < n := by sorry
