-- Prove2me | Theorems.hex_7e.hex_b8.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1403
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1403
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:54.306302+00:00
-- url     : https://prove2.me/theorems/7eb803ca-a379-5368-b242-8bfca5048960
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1403 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1403 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_f7.Def_syracuseSevenMod32New32Step18Wave106Chunk1403Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1403 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1403Classes) :
    syracuseStep^[19] n < n := by sorry
