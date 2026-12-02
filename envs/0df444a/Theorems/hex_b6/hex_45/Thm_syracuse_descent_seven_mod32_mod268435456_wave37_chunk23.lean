-- Prove2me | Theorems.hex_b6.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk23
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk23
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:07.539155+00:00
-- url     : https://prove2.me/theorems/b645a357-d27d-549a-b709-0f87344d52f7
-- title:
--   Syracuse 15-step descent, wave 37 chunk 23 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 23 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_e3.Def_syracuseSevenMod32New32Step18Wave37Chunk23Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk23 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk23Classes) :
    syracuseStep^[19] n < n := by sorry
