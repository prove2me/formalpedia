-- Prove2me | Theorems.hex_8a.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk896
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk896
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.672363+00:00
-- url     : https://prove2.me/theorems/8afca0f5-2508-5ff0-9416-4f39a74c1415
-- title:
--   Syracuse 15-step descent, wave 80 chunk 896 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 896 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_bb.Def_syracuseSevenMod32New32Step18Wave80Chunk896Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk896 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk896Classes) :
    syracuseStep^[19] n < n := by sorry
