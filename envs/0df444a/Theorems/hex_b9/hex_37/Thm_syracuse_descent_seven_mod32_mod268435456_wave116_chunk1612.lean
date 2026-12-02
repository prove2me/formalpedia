-- Prove2me | Theorems.hex_b9.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1612
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1612
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.887159+00:00
-- url     : https://prove2.me/theorems/b937e081-4f3a-5135-b607-3f0bdf93254a
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1612 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1612 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_18.Def_syracuseSevenMod32New32Step18Wave116Chunk1612Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1612 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1612Classes) :
    syracuseStep^[19] n < n := by sorry
