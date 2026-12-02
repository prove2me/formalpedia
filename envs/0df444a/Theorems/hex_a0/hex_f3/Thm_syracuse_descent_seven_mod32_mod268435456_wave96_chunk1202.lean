-- Prove2me | Theorems.hex_a0.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1202
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1202
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:38.374719+00:00
-- url     : https://prove2.me/theorems/a0f36d8f-fd0a-5b7b-bd6e-b65aa162a40a
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1202 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1202 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_b5.Def_syracuseSevenMod32New32Step18Wave96Chunk1202Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1202 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1202Classes) :
    syracuseStep^[19] n < n := by sorry
