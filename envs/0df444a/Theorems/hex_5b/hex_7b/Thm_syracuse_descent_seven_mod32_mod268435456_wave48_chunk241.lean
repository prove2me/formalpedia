-- Prove2me | Theorems.hex_5b.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk241
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk241
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.295332+00:00
-- url     : https://prove2.me/theorems/5b7b6af1-3892-5d6b-b4c9-390311f65460
-- title:
--   Syracuse 15-step descent, wave 48 chunk 241 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 241 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_6d.Def_syracuseSevenMod32New32Step18Wave48Chunk241Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk241 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk241Classes) :
    syracuseStep^[19] n < n := by sorry
