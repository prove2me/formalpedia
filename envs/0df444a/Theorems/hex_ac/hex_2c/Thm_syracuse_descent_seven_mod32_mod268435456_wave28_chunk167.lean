-- Prove2me | Theorems.hex_ac.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk167
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk167
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.079241+00:00
-- url     : https://prove2.me/theorems/ac2c96e7-48bf-577d-9d93-d98b0cb6aed9
-- title:
--   Syracuse 15-step descent, wave 28 chunk 167 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 167 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_6e.Def_syracuseSevenMod32New30Step14Wave28Chunk167Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk167 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk167Classes) :
    syracuseStep^[15] n < n := by sorry
