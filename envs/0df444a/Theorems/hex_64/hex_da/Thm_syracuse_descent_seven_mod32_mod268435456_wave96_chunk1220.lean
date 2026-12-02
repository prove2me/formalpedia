-- Prove2me | Theorems.hex_64.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1220
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1220
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:46.890301+00:00
-- url     : https://prove2.me/theorems/64da2a4d-6cde-5a40-8f59-b278be660079
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1220 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1220 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ef.hex_01.Def_syracuseSevenMod32New32Step18Wave96Chunk1220Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1220 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1220Classes) :
    syracuseStep^[19] n < n := by sorry
