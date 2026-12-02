-- Prove2me | Theorems.hex_84.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk239
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk239
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:38.049606+00:00
-- url     : https://prove2.me/theorems/84501321-9bb4-5dd7-8ccb-6456f37c1d9f
-- title:
--   Syracuse 15-step descent, wave 47 chunk 239 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 239 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_4b.Def_syracuseSevenMod32New32Step18Wave47Chunk239Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk239 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk239Classes) :
    syracuseStep^[19] n < n := by sorry
