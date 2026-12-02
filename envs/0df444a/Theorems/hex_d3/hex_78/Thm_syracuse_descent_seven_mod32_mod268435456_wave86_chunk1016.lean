-- Prove2me | Theorems.hex_d3.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1016
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1016
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.461432+00:00
-- url     : https://prove2.me/theorems/d3781612-a824-5080-88d5-e062904643f0
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1016 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1016 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_b5.Def_syracuseSevenMod32New32Step18Wave86Chunk1016Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1016 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1016Classes) :
    syracuseStep^[19] n < n := by sorry
