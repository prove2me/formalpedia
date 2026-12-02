-- Prove2me | Theorems.hex_c9.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk975
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk975
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:35.167282+00:00
-- url     : https://prove2.me/theorems/c9531f0b-938a-5404-b7cd-be2071f5a0bf
-- title:
--   Syracuse 15-step descent, wave 84 chunk 975 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 975 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_60.Def_syracuseSevenMod32New32Step18Wave84Chunk975Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk975 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk975Classes) :
    syracuseStep^[19] n < n := by sorry
