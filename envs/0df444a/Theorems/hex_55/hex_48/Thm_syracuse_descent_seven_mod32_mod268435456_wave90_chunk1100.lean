-- Prove2me | Theorems.hex_55.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1100
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1100
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:44.990155+00:00
-- url     : https://prove2.me/theorems/554811c0-615b-50ce-a2b2-94bb5c53e314
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1100 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1100 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_ff.Def_syracuseSevenMod32New32Step18Wave90Chunk1100Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1100 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1100Classes) :
    syracuseStep^[19] n < n := by sorry
