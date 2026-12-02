-- Prove2me | Theorems.hex_b2.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk488
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk488
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:21.822056+00:00
-- url     : https://prove2.me/theorems/b2a01a48-8abe-5aa5-9965-e78d53d390d5
-- title:
--   Syracuse 15-step descent, wave 60 chunk 488 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 488 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_69.Def_syracuseSevenMod32New32Step18Wave60Chunk488Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk488 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk488Classes) :
    syracuseStep^[19] n < n := by sorry
