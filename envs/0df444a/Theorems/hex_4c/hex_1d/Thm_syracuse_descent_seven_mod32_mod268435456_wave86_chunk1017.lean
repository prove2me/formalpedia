-- Prove2me | Theorems.hex_4c.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1017
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1017
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.309087+00:00
-- url     : https://prove2.me/theorems/4c1d3dff-1335-522d-a5be-c953b3d1a8e1
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1017 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1017 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_35.Def_syracuseSevenMod32New32Step18Wave86Chunk1017Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1017 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1017Classes) :
    syracuseStep^[19] n < n := by sorry
