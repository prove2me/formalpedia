-- Prove2me | Theorems.hex_64.hex_02.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk281
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk281
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:49.477531+00:00
-- url     : https://prove2.me/theorems/6402ff63-7657-5841-9901-781bdc89af3e
-- title:
--   Syracuse 15-step descent, wave 50 chunk 281 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 281 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_cc.Def_syracuseSevenMod32New32Step18Wave50Chunk281Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk281 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk281Classes) :
    syracuseStep^[19] n < n := by sorry
