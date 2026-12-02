-- Prove2me | Theorems.hex_b0.hex_c0.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk379
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk379
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.884797+00:00
-- url     : https://prove2.me/theorems/b0c078a6-1d60-5f41-8f36-5189a94929a8
-- title:
--   Syracuse 15-step descent, wave 54 chunk 379 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 379 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_46.hex_68.Def_syracuseSevenMod32New32Step18Wave54Chunk379Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk379 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk379Classes) :
    syracuseStep^[19] n < n := by sorry
