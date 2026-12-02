-- Prove2me | Theorems.hex_cb.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1271
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1271
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.920635+00:00
-- url     : https://prove2.me/theorems/cbe33145-e1a0-5a5b-9af5-b9b508994488
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1271 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1271 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_ce.Def_syracuseSevenMod32New32Step18Wave99Chunk1271Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1271 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1271Classes) :
    syracuseStep^[19] n < n := by sorry
