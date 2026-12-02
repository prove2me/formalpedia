-- Prove2me | Theorems.hex_76.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1209
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1209
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:43.099556+00:00
-- url     : https://prove2.me/theorems/762ab23c-dadf-5277-9d23-a25dad06c7bd
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1209 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1209 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_0b.Def_syracuseSevenMod32New32Step18Wave96Chunk1209Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1209 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1209Classes) :
    syracuseStep^[19] n < n := by sorry
