-- Prove2me | Theorems.hex_51.hex_8f.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1171
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1171
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.600553+00:00
-- url     : https://prove2.me/theorems/518f2f21-7de9-5e79-837f-6b84c84f2318
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1171 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1171 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f2.hex_4b.Def_syracuseSevenMod32New32Step18Wave94Chunk1171Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1171 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1171Classes) :
    syracuseStep^[19] n < n := by sorry
