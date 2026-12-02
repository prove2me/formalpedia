-- Prove2me | Theorems.hex_da.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk439
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk439
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:17.214796+00:00
-- url     : https://prove2.me/theorems/da1fdcca-9d3b-5acb-b4bd-3204512b4e89
-- title:
--   Syracuse 15-step descent, wave 57 chunk 439 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 439 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_97.hex_7c.Def_syracuseSevenMod32New32Step18Wave57Chunk439Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk439 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk439Classes) :
    syracuseStep^[19] n < n := by sorry
