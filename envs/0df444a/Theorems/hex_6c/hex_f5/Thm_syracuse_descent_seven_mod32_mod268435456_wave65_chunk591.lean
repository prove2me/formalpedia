-- Prove2me | Theorems.hex_6c.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk591
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk591
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.769146+00:00
-- url     : https://prove2.me/theorems/6cf5b0e3-1384-57ff-9eb7-2d295f24effb
-- title:
--   Syracuse 15-step descent, wave 65 chunk 591 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 591 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_b0.Def_syracuseSevenMod32New32Step18Wave65Chunk591Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk591 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk591Classes) :
    syracuseStep^[19] n < n := by sorry
