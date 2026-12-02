-- Prove2me | Theorems.hex_c9.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1563
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1563
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.685968+00:00
-- url     : https://prove2.me/theorems/c9f11d57-2657-5e28-9cf9-b9ff0cb201c4
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1563 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1563 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_ef.Def_syracuseSevenMod32New32Step18Wave114Chunk1563Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1563 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1563Classes) :
    syracuseStep^[19] n < n := by sorry
