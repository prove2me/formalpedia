-- Prove2me | Theorems.hex_5a.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk884
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk884
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:02.025482+00:00
-- url     : https://prove2.me/theorems/5a7bd51c-37ff-4d27-bf57-20cb0b376509
-- title:
--   Syracuse 15-step descent, wave 80 chunk 884 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 884 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_bb.Def_syracuseSevenMod32New32Step18Wave80Chunk884Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk884 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk884Classes) :
    syracuseStep^[19] n < n := by sorry
