-- Prove2me | Theorems.hex_96.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk197
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk197
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:34.02036+00:00
-- url     : https://prove2.me/theorems/961f3d66-5069-53bf-a129-75acaaf8e26e
-- title:
--   Syracuse 15-step descent, wave 45 chunk 197 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 197 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_92.Def_syracuseSevenMod32New32Step18Wave45Chunk197Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk197 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk197Classes) :
    syracuseStep^[19] n < n := by sorry
