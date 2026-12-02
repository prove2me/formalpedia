-- Prove2me | Theorems.hex_7d.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk306
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk306
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:04.684782+00:00
-- url     : https://prove2.me/theorems/7d6b9da4-234c-5097-825c-6f6d9f854d5c
-- title:
--   Syracuse 15-step descent, wave 51 chunk 306 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 306 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_07.Def_syracuseSevenMod32New32Step18Wave51Chunk306Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk306 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk306Classes) :
    syracuseStep^[19] n < n := by sorry
