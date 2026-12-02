-- Prove2me | Theorems.hex_cc.hex_35.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1266
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1266
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:33.519375+00:00
-- url     : https://prove2.me/theorems/cc35f558-4f96-50cc-a1da-ec7f4eb4a688
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1266 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1266 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_cb.Def_syracuseSevenMod32New32Step18Wave99Chunk1266Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1266 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1266Classes) :
    syracuseStep^[19] n < n := by sorry
