-- Prove2me | Theorems.hex_ce.hex_00.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk92
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk92
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.230725+00:00
-- url     : https://prove2.me/theorems/ce00bcda-ca6b-59ad-95fc-10dbf98ed750
-- title:
--   Syracuse 15-step descent, wave 40 chunk 92 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 92 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_f0.Def_syracuseSevenMod32New32Step18Wave40Chunk92Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk92 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk92Classes) :
    syracuseStep^[19] n < n := by sorry
