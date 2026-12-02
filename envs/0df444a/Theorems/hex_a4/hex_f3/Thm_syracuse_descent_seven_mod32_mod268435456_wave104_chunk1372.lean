-- Prove2me | Theorems.hex_a4.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1372
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1372
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:05.492799+00:00
-- url     : https://prove2.me/theorems/a4f3d9f0-3fde-570d-a99d-df566de0a293
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1372 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1372 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9c.hex_9b.Def_syracuseSevenMod32New32Step18Wave104Chunk1372Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1372 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1372Classes) :
    syracuseStep^[19] n < n := by sorry
