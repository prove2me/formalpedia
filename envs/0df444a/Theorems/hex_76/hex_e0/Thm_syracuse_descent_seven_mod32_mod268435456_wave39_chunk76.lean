-- Prove2me | Theorems.hex_76.hex_e0.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk76
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk76
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:51.90337+00:00
-- url     : https://prove2.me/theorems/76e0ce10-2239-5c5c-9b29-244615f25693
-- title:
--   Syracuse 15-step descent, wave 39 chunk 76 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 76 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_56.hex_24.Def_syracuseSevenMod32New32Step18Wave39Chunk76Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk76 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk76Classes) :
    syracuseStep^[19] n < n := by sorry
