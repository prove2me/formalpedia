-- Prove2me | Theorems.hex_6b.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1681
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1681
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:33.84796+00:00
-- url     : https://prove2.me/theorems/6b98c9a2-ad94-50da-b13b-b75a3eca8967
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1681 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1681 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_63.Def_syracuseSevenMod32New32Step18Wave120Chunk1681Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1681 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1681Classes) :
    syracuseStep^[19] n < n := by sorry
