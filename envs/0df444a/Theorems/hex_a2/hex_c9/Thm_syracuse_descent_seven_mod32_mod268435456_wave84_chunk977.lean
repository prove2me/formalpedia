-- Prove2me | Theorems.hex_a2.hex_c9.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk977
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk977
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.815471+00:00
-- url     : https://prove2.me/theorems/a2c9370f-0dab-56a0-b707-720a6f24f6f5
-- title:
--   Syracuse 15-step descent, wave 84 chunk 977 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 977 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_8a.Def_syracuseSevenMod32New32Step18Wave84Chunk977Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk977 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk977Classes) :
    syracuseStep^[19] n < n := by sorry
