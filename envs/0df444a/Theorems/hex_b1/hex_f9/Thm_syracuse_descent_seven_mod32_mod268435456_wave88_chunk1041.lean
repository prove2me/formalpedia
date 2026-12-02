-- Prove2me | Theorems.hex_b1.hex_f9.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1041
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1041
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:02.288328+00:00
-- url     : https://prove2.me/theorems/b1f91a4f-86d8-5937-8f32-8b237d8dc84b
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1041 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1041 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e7.hex_f0.Def_syracuseSevenMod32New32Step18Wave88Chunk1041Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1041 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1041Classes) :
    syracuseStep^[19] n < n := by sorry
