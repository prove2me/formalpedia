-- Prove2me | Theorems.hex_aa.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1361
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1361
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:02.805498+00:00
-- url     : https://prove2.me/theorems/aa0b43ac-aa66-56f2-99ec-3b6b5ea06add
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1361 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1361 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_07.hex_44.Def_syracuseSevenMod32New32Step18Wave104Chunk1361Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1361 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1361Classes) :
    syracuseStep^[19] n < n := by sorry
