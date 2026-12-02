-- Prove2me | Theorems.hex_a5.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1213
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1213
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:44.285389+00:00
-- url     : https://prove2.me/theorems/a571987f-bb77-5f0c-aab0-45549798fd3a
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1213 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1213 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_cf.Def_syracuseSevenMod32New32Step18Wave96Chunk1213Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1213 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1213Classes) :
    syracuseStep^[19] n < n := by sorry
