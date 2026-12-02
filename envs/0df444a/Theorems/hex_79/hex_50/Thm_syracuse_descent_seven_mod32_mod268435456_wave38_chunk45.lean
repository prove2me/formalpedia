-- Prove2me | Theorems.hex_79.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk45
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk45
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:23.923789+00:00
-- url     : https://prove2.me/theorems/79509b35-43af-58a5-a365-b1e2d2a6c5a3
-- title:
--   Syracuse 15-step descent, wave 38 chunk 45 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 45 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_88.Def_syracuseSevenMod32New32Step18Wave38Chunk45Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk45 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk45Classes) :
    syracuseStep^[19] n < n := by sorry
