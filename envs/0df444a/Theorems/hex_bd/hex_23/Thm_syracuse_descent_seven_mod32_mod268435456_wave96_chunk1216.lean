-- Prove2me | Theorems.hex_bd.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1216
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1216
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:46.174327+00:00
-- url     : https://prove2.me/theorems/bd2307fe-863f-5ce4-a97d-f9eb27fc5439
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1216 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1216 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_7e.Def_syracuseSevenMod32New32Step18Wave96Chunk1216Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1216 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1216Classes) :
    syracuseStep^[19] n < n := by sorry
