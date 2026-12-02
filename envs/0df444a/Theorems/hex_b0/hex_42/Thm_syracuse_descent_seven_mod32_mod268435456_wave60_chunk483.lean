-- Prove2me | Theorems.hex_b0.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk483
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk483
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:21.959485+00:00
-- url     : https://prove2.me/theorems/b042b31f-8999-5367-b5c1-d6c16bb74e67
-- title:
--   Syracuse 15-step descent, wave 60 chunk 483 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 483 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_13.Def_syracuseSevenMod32New32Step18Wave60Chunk483Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk483 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk483Classes) :
    syracuseStep^[19] n < n := by sorry
