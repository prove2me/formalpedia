-- Prove2me | Theorems.hex_bb.hex_01.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1689
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1689
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:33.901786+00:00
-- url     : https://prove2.me/theorems/bb0195b5-7794-5639-90bd-74e601657eff
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1689 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1689 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_ee.Def_syracuseSevenMod32New32Step18Wave120Chunk1689Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1689 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1689Classes) :
    syracuseStep^[19] n < n := by sorry
