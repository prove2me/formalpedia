-- Prove2me | Theorems.hex_49.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk15
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk15
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:36.398154+00:00
-- url     : https://prove2.me/theorems/49d2361e-eadf-5a82-84d9-6791b69d39dc
-- title:
--   Syracuse 15-step descent, wave 36 chunk 15 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 15 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_28.Def_syracuseSevenMod32New32Step18Wave36Chunk15Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk15 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk15Classes) :
    syracuseStep^[19] n < n := by sorry
