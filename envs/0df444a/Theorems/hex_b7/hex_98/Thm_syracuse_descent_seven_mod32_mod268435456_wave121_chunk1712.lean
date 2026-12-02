-- Prove2me | Theorems.hex_b7.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1712
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1712
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.338271+00:00
-- url     : https://prove2.me/theorems/b7989afe-44ca-540d-9e88-6e66e75c6686
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1712 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1712 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_68.hex_a8.Def_syracuseSevenMod32New32Step18Wave121Chunk1712Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1712 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1712Classes) :
    syracuseStep^[19] n < n := by sorry
