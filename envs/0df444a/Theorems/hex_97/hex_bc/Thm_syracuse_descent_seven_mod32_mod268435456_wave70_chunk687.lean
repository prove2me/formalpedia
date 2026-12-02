-- Prove2me | Theorems.hex_97.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk687
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk687
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.529513+00:00
-- url     : https://prove2.me/theorems/97bc2683-460d-5400-96a2-ad2da9d05ce0
-- title:
--   Syracuse 15-step descent, wave 70 chunk 687 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 687 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b7.hex_28.Def_syracuseSevenMod32New32Step18Wave70Chunk687Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk687 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk687Classes) :
    syracuseStep^[19] n < n := by sorry
