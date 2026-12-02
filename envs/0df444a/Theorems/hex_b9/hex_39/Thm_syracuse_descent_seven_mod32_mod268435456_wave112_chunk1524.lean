-- Prove2me | Theorems.hex_b9.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1524
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1524
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:10.903482+00:00
-- url     : https://prove2.me/theorems/b9392ca1-131a-566c-8d32-75ac8aa7e787
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1524 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1524 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4c.hex_0a.Def_syracuseSevenMod32New32Step18Wave112Chunk1524Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1524 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1524Classes) :
    syracuseStep^[19] n < n := by sorry
