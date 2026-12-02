-- Prove2me | Theorems.hex_a8.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk61
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk61
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:49.810987+00:00
-- url     : https://prove2.me/theorems/a8d31a7f-75b1-56b5-9e8a-629f00ceb1cd
-- title:
--   Syracuse 15-step descent, wave 39 chunk 61 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 61 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_26.hex_6a.Def_syracuseSevenMod32New32Step18Wave39Chunk61Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk61 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk61Classes) :
    syracuseStep^[19] n < n := by sorry
