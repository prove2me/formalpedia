-- Prove2me | Theorems.hex_86.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk298
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk298
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:52.099025+00:00
-- url     : https://prove2.me/theorems/86b4fa34-4782-51d8-aaeb-67b3613c0847
-- title:
--   Syracuse 15-step descent, wave 50 chunk 298 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 298 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_b0.Def_syracuseSevenMod32New32Step18Wave50Chunk298Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk298 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk298Classes) :
    syracuseStep^[19] n < n := by sorry
