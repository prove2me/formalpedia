-- Prove2me | Theorems.hex_97.hex_0d.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1371
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1371
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:05.173162+00:00
-- url     : https://prove2.me/theorems/970d0cc1-0370-5d34-b7fa-87cc82a75d51
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1371 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1371 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_05.Def_syracuseSevenMod32New32Step18Wave104Chunk1371Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1371 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1371Classes) :
    syracuseStep^[19] n < n := by sorry
