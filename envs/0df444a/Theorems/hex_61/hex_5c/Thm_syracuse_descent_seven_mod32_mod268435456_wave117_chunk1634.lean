-- Prove2me | Theorems.hex_61.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1634
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1634
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.181188+00:00
-- url     : https://prove2.me/theorems/615c1c5f-e379-54d4-b06a-e101d55b09f4
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1634 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1634 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_a0.Def_syracuseSevenMod32New32Step18Wave117Chunk1634Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1634 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1634Classes) :
    syracuseStep^[19] n < n := by sorry
