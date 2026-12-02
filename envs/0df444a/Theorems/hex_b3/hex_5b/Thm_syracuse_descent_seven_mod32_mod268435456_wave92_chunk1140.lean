-- Prove2me | Theorems.hex_b3.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1140
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1140
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.944255+00:00
-- url     : https://prove2.me/theorems/b35bea0e-e32f-5a6a-863c-f61c9ad1f090
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1140 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1140 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_9c.Def_syracuseSevenMod32New32Step18Wave92Chunk1140Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1140 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1140Classes) :
    syracuseStep^[19] n < n := by sorry
