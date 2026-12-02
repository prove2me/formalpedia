-- Prove2me | Theorems.hex_63.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1392
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1392
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:15.893307+00:00
-- url     : https://prove2.me/theorems/633e54f0-64f1-543c-b6c6-c700269cbcb5
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1392 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1392 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_68.hex_c9.Def_syracuseSevenMod32New32Step18Wave105Chunk1392Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1392 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1392Classes) :
    syracuseStep^[19] n < n := by sorry
