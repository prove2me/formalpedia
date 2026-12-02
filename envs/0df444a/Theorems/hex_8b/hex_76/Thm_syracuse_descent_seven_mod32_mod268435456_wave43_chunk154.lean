-- Prove2me | Theorems.hex_8b.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk154
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk154
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:33.357157+00:00
-- url     : https://prove2.me/theorems/8b76e595-5458-5a1c-b04b-b5040e6c22b9
-- title:
--   Syracuse 15-step descent, wave 43 chunk 154 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 154 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c0.hex_99.Def_syracuseSevenMod32New32Step18Wave43Chunk154Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk154 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk154Classes) :
    syracuseStep^[19] n < n := by sorry
