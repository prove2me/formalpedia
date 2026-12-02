-- Prove2me | Theorems.hex_76.hex_36.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk57
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk57
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.86917+00:00
-- url     : https://prove2.me/theorems/763612d5-bd8f-5db1-a8ad-ea70eacd5e81
-- title:
--   Syracuse 15-step descent, wave 38 chunk 57 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 57 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_c5.Def_syracuseSevenMod32New32Step18Wave38Chunk57Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk57 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk57Classes) :
    syracuseStep^[19] n < n := by sorry
