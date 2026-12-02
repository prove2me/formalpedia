-- Prove2me | Theorems.hex_b9.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk201
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk201
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:21:58.829557+00:00
-- url     : https://prove2.me/theorems/b9f13404-4422-5a17-9e14-d65f1cd34df2
-- title:
--   Syracuse 15-step descent, wave 46 chunk 201 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 201 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_f2.Def_syracuseSevenMod32New32Step18Wave46Chunk201Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk201 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk201Classes) :
    syracuseStep^[19] n < n := by sorry
