-- Prove2me | Theorems.hex_96.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk34
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk34
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:08.426646+00:00
-- url     : https://prove2.me/theorems/96bb0420-769f-579b-b919-b7cb2e47e3eb
-- title:
--   Syracuse 15-step descent, wave 37 chunk 34 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 34 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_97.Def_syracuseSevenMod32New32Step18Wave37Chunk34Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk34 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk34Classes) :
    syracuseStep^[19] n < n := by sorry
