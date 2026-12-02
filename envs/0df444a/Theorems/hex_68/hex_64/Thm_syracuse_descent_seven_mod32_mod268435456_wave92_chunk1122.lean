-- Prove2me | Theorems.hex_68.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1122
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1122
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:28.491956+00:00
-- url     : https://prove2.me/theorems/68645701-5022-5c55-aa9e-31fcd78252ca
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1122 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1122 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d2.hex_26.Def_syracuseSevenMod32New32Step18Wave92Chunk1122Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1122 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1122Classes) :
    syracuseStep^[19] n < n := by sorry
