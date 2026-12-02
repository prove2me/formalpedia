-- Prove2me | Theorems.hex_a0.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1522
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1522
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:11.152176+00:00
-- url     : https://prove2.me/theorems/a03c42b7-1e89-541f-8ad0-03a32d5f54fd
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1522 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1522 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_50.Def_syracuseSevenMod32New32Step18Wave112Chunk1522Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1522 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1522Classes) :
    syracuseStep^[19] n < n := by sorry
