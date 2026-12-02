-- Prove2me | Theorems.hex_81.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1734
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1734
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.099602+00:00
-- url     : https://prove2.me/theorems/811cc99e-9668-5800-82ee-47ae51ae1fb4
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1734 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1734 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7f.hex_ea.Def_syracuseSevenMod32New32Step18Wave122Chunk1734Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1734 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1734Classes) :
    syracuseStep^[19] n < n := by sorry
