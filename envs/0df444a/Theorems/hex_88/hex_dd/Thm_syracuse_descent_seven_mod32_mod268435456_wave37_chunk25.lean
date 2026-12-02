-- Prove2me | Theorems.hex_88.hex_dd.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk25
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk25
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:07.755497+00:00
-- url     : https://prove2.me/theorems/88dde239-b35c-5bf4-9135-7d07398cf134
-- title:
--   Syracuse 15-step descent, wave 37 chunk 25 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 25 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8d.hex_2d.Def_syracuseSevenMod32New32Step18Wave37Chunk25Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk25 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk25Classes) :
    syracuseStep^[19] n < n := by sorry
