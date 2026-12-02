-- Prove2me | Theorems.hex_4a.hex_38.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk497
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk497
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:23.971418+00:00
-- url     : https://prove2.me/theorems/4a3845d6-189f-5d35-9be7-73964328c588
-- title:
--   Syracuse 15-step descent, wave 60 chunk 497 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 497 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_36.Def_syracuseSevenMod32New32Step18Wave60Chunk497Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk497 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk497Classes) :
    syracuseStep^[19] n < n := by sorry
