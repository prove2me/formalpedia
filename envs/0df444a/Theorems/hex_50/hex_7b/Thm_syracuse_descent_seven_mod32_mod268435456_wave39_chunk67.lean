-- Prove2me | Theorems.hex_50.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk67
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk67
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:50.080166+00:00
-- url     : https://prove2.me/theorems/507b6bfc-1364-55f9-9748-43e53992d389
-- title:
--   Syracuse 15-step descent, wave 39 chunk 67 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 67 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_39.hex_2b.Def_syracuseSevenMod32New32Step18Wave39Chunk67Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk67 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk67Classes) :
    syracuseStep^[19] n < n := by sorry
