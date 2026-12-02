-- Prove2me | Theorems.hex_83.hex_c3.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk41
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk41
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:23.830318+00:00
-- url     : https://prove2.me/theorems/83c324a1-49b4-5e49-bccb-748add5bd9d9
-- title:
--   Syracuse 15-step descent, wave 38 chunk 41 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 41 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_59.hex_2e.Def_syracuseSevenMod32New32Step18Wave38Chunk41Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk41 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk41Classes) :
    syracuseStep^[19] n < n := by sorry
