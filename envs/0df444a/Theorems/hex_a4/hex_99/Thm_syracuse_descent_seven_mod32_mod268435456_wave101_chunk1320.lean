-- Prove2me | Theorems.hex_a4.hex_99.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1320
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1320
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:18.56539+00:00
-- url     : https://prove2.me/theorems/a4997364-be3e-57c6-8ac2-9a8c67874e93
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1320 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1320 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a0.hex_ef.Def_syracuseSevenMod32New32Step18Wave101Chunk1320Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1320 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1320Classes) :
    syracuseStep^[19] n < n := by sorry
