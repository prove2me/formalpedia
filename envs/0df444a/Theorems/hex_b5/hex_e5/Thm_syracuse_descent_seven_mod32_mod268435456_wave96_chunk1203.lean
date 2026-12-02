-- Prove2me | Theorems.hex_b5.hex_e5.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1203
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1203
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:40.193502+00:00
-- url     : https://prove2.me/theorems/b5e51d6a-e0d9-51f0-9a58-d5a828a42a0d
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1203 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1203 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_79.hex_76.Def_syracuseSevenMod32New32Step18Wave96Chunk1203Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1203 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1203Classes) :
    syracuseStep^[19] n < n := by sorry
