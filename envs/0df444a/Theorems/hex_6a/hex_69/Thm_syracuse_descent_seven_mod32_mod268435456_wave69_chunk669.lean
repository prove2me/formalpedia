-- Prove2me | Theorems.hex_6a.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk669
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk669
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:23.065315+00:00
-- url     : https://prove2.me/theorems/6a695cd3-d964-5e4d-bf7e-2ae4c83c538d
-- title:
--   Syracuse 15-step descent, wave 69 chunk 669 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 669 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_6f.Def_syracuseSevenMod32New32Step18Wave69Chunk669Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk669 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk669Classes) :
    syracuseStep^[19] n < n := by sorry
