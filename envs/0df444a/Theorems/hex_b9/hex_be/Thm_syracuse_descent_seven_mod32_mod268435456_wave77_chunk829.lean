-- Prove2me | Theorems.hex_b9.hex_be.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk829
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk829
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:32.978708+00:00
-- url     : https://prove2.me/theorems/b9bea9c6-5841-54eb-8c37-cb563e54591a
-- title:
--   Syracuse 15-step descent, wave 77 chunk 829 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 829 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_3c.Def_syracuseSevenMod32New32Step18Wave77Chunk829Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk829 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk829Classes) :
    syracuseStep^[19] n < n := by sorry
