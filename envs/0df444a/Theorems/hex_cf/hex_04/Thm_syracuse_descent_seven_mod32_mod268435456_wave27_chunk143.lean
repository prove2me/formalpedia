-- Prove2me | Theorems.hex_cf.hex_04.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk143
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk143
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:35.525817+00:00
-- url     : https://prove2.me/theorems/cf047a85-cb2a-529c-ae80-250079b69512
-- title:
--   Syracuse 15-step descent, wave 27 chunk 143 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 143 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_2a.Def_syracuseSevenMod32New30Step14Wave27Chunk143Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk143 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk143Classes) :
    syracuseStep^[15] n < n := by sorry
