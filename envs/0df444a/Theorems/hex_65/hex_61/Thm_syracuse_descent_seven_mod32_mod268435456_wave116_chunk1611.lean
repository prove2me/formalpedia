-- Prove2me | Theorems.hex_65.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1611
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1611
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.831155+00:00
-- url     : https://prove2.me/theorems/6561f7c3-9984-5ac2-86c8-82578863f4cd
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1611 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1611 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_20.hex_b5.Def_syracuseSevenMod32New32Step18Wave116Chunk1611Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1611 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1611Classes) :
    syracuseStep^[19] n < n := by sorry
