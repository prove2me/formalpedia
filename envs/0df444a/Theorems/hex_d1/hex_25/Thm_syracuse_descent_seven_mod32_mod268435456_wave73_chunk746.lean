-- Prove2me | Theorems.hex_d1.hex_25.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk746
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk746
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:38.812162+00:00
-- url     : https://prove2.me/theorems/d125cf5f-e90b-51a7-a5d8-f8f4aa17a1eb
-- title:
--   Syracuse 15-step descent, wave 73 chunk 746 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 746 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8b.hex_83.Def_syracuseSevenMod32New32Step18Wave73Chunk746Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk746 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk746Classes) :
    syracuseStep^[19] n < n := by sorry
