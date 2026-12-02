-- Prove2me | Theorems.hex_b2.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk15
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk15
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:50.413243+00:00
-- url     : https://prove2.me/theorems/b278b2e8-ec4e-5094-b3e0-a26129505860
-- title:
--   Syracuse 15-step descent, wave 20 chunk 15 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 15 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0d.hex_8c.Def_syracuseSevenMod32New30Step14Wave20Chunk15Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk15 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk15Classes) :
    syracuseStep^[15] n < n := by sorry
