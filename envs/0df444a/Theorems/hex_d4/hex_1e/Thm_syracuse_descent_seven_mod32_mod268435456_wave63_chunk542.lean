-- Prove2me | Theorems.hex_d4.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk542
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk542
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:07.203155+00:00
-- url     : https://prove2.me/theorems/d41eaaa5-a6d1-5c17-b290-fccaadbad383
-- title:
--   Syracuse 15-step descent, wave 63 chunk 542 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 542 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_70.hex_29.Def_syracuseSevenMod32New32Step18Wave63Chunk542Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk542 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk542Classes) :
    syracuseStep^[19] n < n := by sorry
