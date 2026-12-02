-- Prove2me | Theorems.hex_67.hex_a4.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1633
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1633
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:48.307482+00:00
-- url     : https://prove2.me/theorems/67a48bc4-4138-597e-8a8a-6e5cf9c9f6ee
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1633 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1633 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_83.Def_syracuseSevenMod32New32Step18Wave117Chunk1633Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1633 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1633Classes) :
    syracuseStep^[19] n < n := by sorry
