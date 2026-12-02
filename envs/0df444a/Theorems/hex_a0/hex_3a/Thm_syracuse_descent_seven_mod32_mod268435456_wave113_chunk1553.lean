-- Prove2me | Theorems.hex_a0.hex_3a.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1553
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1553
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.550215+00:00
-- url     : https://prove2.me/theorems/a03ad115-cd0c-58e6-bf6d-2383febbc213
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1553 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1553 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_c0.Def_syracuseSevenMod32New32Step18Wave113Chunk1553Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1553 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1553Classes) :
    syracuseStep^[19] n < n := by sorry
