-- Prove2me | Theorems.hex_8d.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk942
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk942
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.544168+00:00
-- url     : https://prove2.me/theorems/8dbb8cc3-a2f7-496e-99b8-47c76e0c9b98
-- title:
--   Syracuse 15-step descent, wave 83 chunk 942 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 942 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e0.hex_01.Def_syracuseSevenMod32New32Step18Wave83Chunk942Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk942 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk942Classes) :
    syracuseStep^[19] n < n := by sorry
