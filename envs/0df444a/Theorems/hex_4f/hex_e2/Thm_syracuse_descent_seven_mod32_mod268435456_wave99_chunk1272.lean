-- Prove2me | Theorems.hex_4f.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1272
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1272
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.92977+00:00
-- url     : https://prove2.me/theorems/4fe29d7d-0bcd-569c-97ce-b068a34fc887
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1272 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1272 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_da.hex_e0.Def_syracuseSevenMod32New32Step18Wave99Chunk1272Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1272 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1272Classes) :
    syracuseStep^[19] n < n := by sorry
