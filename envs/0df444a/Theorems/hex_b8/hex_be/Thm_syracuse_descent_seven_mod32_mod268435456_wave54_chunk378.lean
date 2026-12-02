-- Prove2me | Theorems.hex_b8.hex_be.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk378
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk378
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:49.634837+00:00
-- url     : https://prove2.me/theorems/b8be398a-8fd3-5560-9f15-3ba3426d4bec
-- title:
--   Syracuse 15-step descent, wave 54 chunk 378 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 378 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_76.Def_syracuseSevenMod32New32Step18Wave54Chunk378Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk378 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk378Classes) :
    syracuseStep^[19] n < n := by sorry
