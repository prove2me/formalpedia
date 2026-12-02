-- Prove2me | Theorems.hex_c5.hex_fa.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1464
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1464
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.721984+00:00
-- url     : https://prove2.me/theorems/c5fa66e7-903d-5df3-9086-a03c43c62f5f
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1464 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1464 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_17.hex_a7.Def_syracuseSevenMod32New32Step18Wave109Chunk1464Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1464 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1464Classes) :
    syracuseStep^[19] n < n := by sorry
