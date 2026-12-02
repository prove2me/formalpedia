-- Prove2me | Theorems.hex_69.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1261
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1261
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:33.97063+00:00
-- url     : https://prove2.me/theorems/695345d1-8609-519c-abe8-7b587a147ec3
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1261 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1261 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_75.hex_3b.Def_syracuseSevenMod32New32Step18Wave99Chunk1261Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1261 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1261Classes) :
    syracuseStep^[19] n < n := by sorry
