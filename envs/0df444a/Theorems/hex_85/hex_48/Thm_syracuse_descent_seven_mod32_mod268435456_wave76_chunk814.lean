-- Prove2me | Theorems.hex_85.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk814
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk814
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:06.993574+00:00
-- url     : https://prove2.me/theorems/85483b3d-d9cf-5ec7-a4d3-e8121cfe25f7
-- title:
--   Syracuse 15-step descent, wave 76 chunk 814 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 814 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_01.Def_syracuseSevenMod32New32Step18Wave76Chunk814Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk814 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk814Classes) :
    syracuseStep^[19] n < n := by sorry
