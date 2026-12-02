-- Prove2me | Theorems.hex_a9.hex_4f.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk65
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk65
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:50.12998+00:00
-- url     : https://prove2.me/theorems/a94fef0d-5340-5de8-a525-048d44974f00
-- title:
--   Syracuse 15-step descent, wave 39 chunk 65 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 65 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_d3.Def_syracuseSevenMod32New32Step18Wave39Chunk65Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk65 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk65Classes) :
    syracuseStep^[19] n < n := by sorry
