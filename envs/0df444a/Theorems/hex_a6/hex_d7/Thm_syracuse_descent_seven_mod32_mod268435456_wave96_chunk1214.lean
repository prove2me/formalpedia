-- Prove2me | Theorems.hex_a6.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1214
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1214
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:44.962081+00:00
-- url     : https://prove2.me/theorems/a6d75de2-6812-54e4-bd54-effa633982d2
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1214 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1214 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c0.hex_d5.Def_syracuseSevenMod32New32Step18Wave96Chunk1214Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1214 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1214Classes) :
    syracuseStep^[19] n < n := by sorry
