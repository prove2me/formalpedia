-- Prove2me | Theorems.hex_c2.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk16
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk16
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:50.365165+00:00
-- url     : https://prove2.me/theorems/c2cdc002-39e4-50f9-b129-06bfff55dacb
-- title:
--   Syracuse 15-step descent, wave 20 chunk 16 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 16 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_03.hex_68.Def_syracuseSevenMod32New30Step14Wave20Chunk16Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk16 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk16Classes) :
    syracuseStep^[15] n < n := by sorry
