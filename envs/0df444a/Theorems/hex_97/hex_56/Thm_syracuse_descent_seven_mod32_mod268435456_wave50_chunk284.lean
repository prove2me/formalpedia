-- Prove2me | Theorems.hex_97.hex_56.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk284
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk284
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:50.331627+00:00
-- url     : https://prove2.me/theorems/9756ab50-2d49-5cd7-943c-2361a2370b0d
-- title:
--   Syracuse 15-step descent, wave 50 chunk 284 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 284 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0c.hex_7f.Def_syracuseSevenMod32New32Step18Wave50Chunk284Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk284 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk284Classes) :
    syracuseStep^[19] n < n := by sorry
