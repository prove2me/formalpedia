-- Prove2me | Theorems.hex_bb.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk255
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk255
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.488744+00:00
-- url     : https://prove2.me/theorems/bb3ebc24-c0f9-534e-a728-b5963b741cf3
-- title:
--   Syracuse 15-step descent, wave 48 chunk 255 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 255 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_6b.Def_syracuseSevenMod32New32Step18Wave48Chunk255Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk255 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk255Classes) :
    syracuseStep^[19] n < n := by sorry
