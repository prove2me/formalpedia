-- Prove2me | Theorems.hex_7e.hex_66.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1215
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1215
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:45.000638+00:00
-- url     : https://prove2.me/theorems/7e66a14c-2a7b-552c-be51-87746286b206
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1215 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1215 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_96.hex_54.Def_syracuseSevenMod32New32Step18Wave96Chunk1215Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1215 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1215Classes) :
    syracuseStep^[19] n < n := by sorry
