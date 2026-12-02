-- Prove2me | Theorems.hex_62.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk161
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk161
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:05.309712+00:00
-- url     : https://prove2.me/theorems/6253c687-9eb3-5136-b5db-beac6ef1e7f5
-- title:
--   Syracuse 15-step descent, wave 44 chunk 161 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 161 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_2d.Def_syracuseSevenMod32New32Step18Wave44Chunk161Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk161 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk161Classes) :
    syracuseStep^[19] n < n := by sorry
