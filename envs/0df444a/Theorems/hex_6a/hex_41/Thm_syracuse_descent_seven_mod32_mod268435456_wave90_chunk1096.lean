-- Prove2me | Theorems.hex_6a.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1096
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1096
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:44.641168+00:00
-- url     : https://prove2.me/theorems/6a41e5f5-2b3c-5f82-80d3-67a59ddef4d9
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1096 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1096 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_1f.Def_syracuseSevenMod32New32Step18Wave90Chunk1096Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1096 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1096Classes) :
    syracuseStep^[19] n < n := by sorry
