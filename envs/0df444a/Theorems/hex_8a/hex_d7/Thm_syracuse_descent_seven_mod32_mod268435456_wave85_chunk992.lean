-- Prove2me | Theorems.hex_8a.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk992
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk992
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:14.570736+00:00
-- url     : https://prove2.me/theorems/8ad732d4-28e2-5aae-ab92-c649b33a4eca
-- title:
--   Syracuse 15-step descent, wave 85 chunk 992 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 992 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_54.Def_syracuseSevenMod32New32Step18Wave85Chunk992Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk992 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk992Classes) :
    syracuseStep^[19] n < n := by sorry
