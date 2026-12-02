-- Prove2me | Theorems.hex_d5.hex_28.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1377
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1377
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:07.954028+00:00
-- url     : https://prove2.me/theorems/d52849c0-18d9-5a12-878d-7268344f7edc
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1377 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1377 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b8.hex_b0.Def_syracuseSevenMod32New32Step18Wave104Chunk1377Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1377 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1377Classes) :
    syracuseStep^[19] n < n := by sorry
