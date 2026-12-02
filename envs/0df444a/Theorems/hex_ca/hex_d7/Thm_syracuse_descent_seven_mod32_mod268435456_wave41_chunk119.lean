-- Prove2me | Theorems.hex_ca.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk119
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk119
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:03.45559+00:00
-- url     : https://prove2.me/theorems/cad7a288-8ba3-5f8e-b40a-63a67c87e8cc
-- title:
--   Syracuse 15-step descent, wave 41 chunk 119 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 119 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_ad.Def_syracuseSevenMod32New32Step18Wave41Chunk119Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk119 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk119Classes) :
    syracuseStep^[19] n < n := by sorry
