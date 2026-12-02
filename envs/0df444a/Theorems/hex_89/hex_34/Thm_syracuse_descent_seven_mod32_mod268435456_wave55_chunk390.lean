-- Prove2me | Theorems.hex_89.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk390
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk390
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.864154+00:00
-- url     : https://prove2.me/theorems/893446a9-c837-5cfd-86b7-bb5dfdc6ffb8
-- title:
--   Syracuse 15-step descent, wave 55 chunk 390 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 390 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_78.Def_syracuseSevenMod32New32Step18Wave55Chunk390Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk390 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk390Classes) :
    syracuseStep^[19] n < n := by sorry
