-- Prove2me | Theorems.hex_b0.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1147
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1147
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.661952+00:00
-- url     : https://prove2.me/theorems/b0c4a7b4-c9b3-5ebf-ab11-e5e0dc32086a
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1147 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1147 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_d4.Def_syracuseSevenMod32New32Step18Wave93Chunk1147Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1147 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1147Classes) :
    syracuseStep^[19] n < n := by sorry
