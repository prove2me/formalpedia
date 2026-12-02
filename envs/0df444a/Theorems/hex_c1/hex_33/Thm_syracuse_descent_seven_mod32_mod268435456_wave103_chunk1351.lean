-- Prove2me | Theorems.hex_c1.hex_33.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1351
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1351
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:50.264153+00:00
-- url     : https://prove2.me/theorems/c13328ba-dff0-54a2-a74e-334641cd558d
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1351 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1351 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_21.Def_syracuseSevenMod32New32Step18Wave103Chunk1351Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1351 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1351Classes) :
    syracuseStep^[19] n < n := by sorry
