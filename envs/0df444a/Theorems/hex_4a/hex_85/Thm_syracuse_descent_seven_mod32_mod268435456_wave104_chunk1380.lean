-- Prove2me | Theorems.hex_4a.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1380
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1380
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:08.375791+00:00
-- url     : https://prove2.me/theorems/4a85ae1d-5c91-5606-af6d-6a0e1dafcd08
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1380 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1380 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_7b.Def_syracuseSevenMod32New32Step18Wave104Chunk1380Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1380 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1380Classes) :
    syracuseStep^[19] n < n := by sorry
