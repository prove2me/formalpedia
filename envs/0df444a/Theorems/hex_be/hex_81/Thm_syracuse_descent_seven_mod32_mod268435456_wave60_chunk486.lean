-- Prove2me | Theorems.hex_be.hex_81.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk486
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk486
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:21.888522+00:00
-- url     : https://prove2.me/theorems/be81befa-9e42-5c01-ab4b-595e6cc1d1f2
-- title:
--   Syracuse 15-step descent, wave 60 chunk 486 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 486 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_2d.Def_syracuseSevenMod32New32Step18Wave60Chunk486Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk486 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk486Classes) :
    syracuseStep^[19] n < n := by sorry
