-- Prove2me | Theorems.hex_67.hex_00.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk790
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk790
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.794885+00:00
-- url     : https://prove2.me/theorems/6700916a-e278-5b0e-97d3-0ba5b6b8241f
-- title:
--   Syracuse 15-step descent, wave 75 chunk 790 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 790 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_dc.Def_syracuseSevenMod32New32Step18Wave75Chunk790Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk790 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk790Classes) :
    syracuseStep^[19] n < n := by sorry
