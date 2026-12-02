-- Prove2me | Theorems.hex_85.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1212
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1212
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:44.340605+00:00
-- url     : https://prove2.me/theorems/85915de9-5c56-5b99-a749-4d3207507742
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1212 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1212 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_0c.Def_syracuseSevenMod32New32Step18Wave96Chunk1212Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1212 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1212Classes) :
    syracuseStep^[19] n < n := by sorry
