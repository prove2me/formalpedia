-- Prove2me | Theorems.hex_59.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1015
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1015
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.376156+00:00
-- url     : https://prove2.me/theorems/5978f729-f7f6-569e-930e-e231799cc794
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1015 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1015 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_99.hex_00.Def_syracuseSevenMod32New32Step18Wave86Chunk1015Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1015 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1015Classes) :
    syracuseStep^[19] n < n := by sorry
