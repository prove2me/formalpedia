-- Prove2me | Theorems.hex_6a.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk100
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk100
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.726409+00:00
-- url     : https://prove2.me/theorems/6a7e99c6-d102-5b1a-b0f2-66878948d99f
-- title:
--   Syracuse 15-step descent, wave 40 chunk 100 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 100 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_c8.Def_syracuseSevenMod32New32Step18Wave40Chunk100Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk100 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk100Classes) :
    syracuseStep^[19] n < n := by sorry
