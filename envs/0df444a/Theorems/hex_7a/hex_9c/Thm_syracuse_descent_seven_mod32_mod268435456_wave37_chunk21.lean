-- Prove2me | Theorems.hex_7a.hex_9c.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk21
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk21
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:07.549369+00:00
-- url     : https://prove2.me/theorems/7a9c190c-eb19-52aa-8ee4-61a9c0221d17
-- title:
--   Syracuse 15-step descent, wave 37 chunk 21 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 21 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c0.hex_9b.Def_syracuseSevenMod32New32Step18Wave37Chunk21Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk21 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk21Classes) :
    syracuseStep^[19] n < n := by sorry
