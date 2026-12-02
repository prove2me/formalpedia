-- Prove2me | Theorems.hex_c7.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk601
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk601
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:25.991841+00:00
-- url     : https://prove2.me/theorems/c7650267-8982-51d2-a7fb-ae8b658ca63a
-- title:
--   Syracuse 15-step descent, wave 66 chunk 601 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 601 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_8f.Def_syracuseSevenMod32New32Step18Wave66Chunk601Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk601 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk601Classes) :
    syracuseStep^[19] n < n := by sorry
