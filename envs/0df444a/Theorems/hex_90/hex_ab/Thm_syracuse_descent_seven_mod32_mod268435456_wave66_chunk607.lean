-- Prove2me | Theorems.hex_90.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk607
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk607
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:25.778491+00:00
-- url     : https://prove2.me/theorems/90ab4bdc-43f7-5b73-856e-493797ba6892
-- title:
--   Syracuse 15-step descent, wave 66 chunk 607 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 607 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_84.Def_syracuseSevenMod32New32Step18Wave66Chunk607Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk607 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk607Classes) :
    syracuseStep^[19] n < n := by sorry
