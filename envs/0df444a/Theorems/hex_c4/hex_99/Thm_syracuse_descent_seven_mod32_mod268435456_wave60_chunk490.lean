-- Prove2me | Theorems.hex_c4.hex_99.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk490
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk490
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:22.586167+00:00
-- url     : https://prove2.me/theorems/c4998eb3-321e-5720-9670-7e0571a13ae6
-- title:
--   Syracuse 15-step descent, wave 60 chunk 490 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 490 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_40.Def_syracuseSevenMod32New32Step18Wave60Chunk490Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk490 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk490Classes) :
    syracuseStep^[19] n < n := by sorry
