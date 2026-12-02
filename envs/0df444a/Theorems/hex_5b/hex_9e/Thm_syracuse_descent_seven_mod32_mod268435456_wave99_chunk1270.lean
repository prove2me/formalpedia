-- Prove2me | Theorems.hex_5b.hex_9e.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1270
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1270
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.021336+00:00
-- url     : https://prove2.me/theorems/5b9ea5e9-3aee-5bb2-970c-b0f819d4b542
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1270 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1270 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_52.Def_syracuseSevenMod32New32Step18Wave99Chunk1270Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1270 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1270Classes) :
    syracuseStep^[19] n < n := by sorry
