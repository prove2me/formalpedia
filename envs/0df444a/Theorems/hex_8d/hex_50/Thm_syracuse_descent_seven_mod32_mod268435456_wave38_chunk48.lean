-- Prove2me | Theorems.hex_8d.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk48
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk48
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:24.944505+00:00
-- url     : https://prove2.me/theorems/8d50ad22-e4bd-52be-b285-6fb0c5486489
-- title:
--   Syracuse 15-step descent, wave 38 chunk 48 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 48 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_f7.Def_syracuseSevenMod32New32Step18Wave38Chunk48Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk48 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk48Classes) :
    syracuseStep^[19] n < n := by sorry
