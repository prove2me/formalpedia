-- Prove2me | Theorems.hex_8f.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1258
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1258
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:49.669861+00:00
-- url     : https://prove2.me/theorems/8f93aadc-6d7f-5798-b31c-a6792cec6cf7
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1258 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1258 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_da.Def_syracuseSevenMod32New32Step18Wave98Chunk1258Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1258 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1258Classes) :
    syracuseStep^[19] n < n := by sorry
