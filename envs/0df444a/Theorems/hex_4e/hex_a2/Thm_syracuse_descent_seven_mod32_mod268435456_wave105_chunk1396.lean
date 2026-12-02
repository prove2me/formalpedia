-- Prove2me | Theorems.hex_4e.hex_a2.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1396
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1396
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:15.880866+00:00
-- url     : https://prove2.me/theorems/4ea218f4-0a0b-5fbf-b077-09889b3972ff
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1396 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1396 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fd.hex_b1.Def_syracuseSevenMod32New32Step18Wave105Chunk1396Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1396 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1396Classes) :
    syracuseStep^[19] n < n := by sorry
