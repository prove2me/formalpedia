-- Prove2me | Theorems.hex_59.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk151
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk151
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.029177+00:00
-- url     : https://prove2.me/theorems/5937e73f-6495-5e0e-9f43-6929fbf4c424
-- title:
--   Syracuse 15-step descent, wave 27 chunk 151 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 151 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e1.hex_8d.Def_syracuseSevenMod32New30Step14Wave27Chunk151Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk151 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk151Classes) :
    syracuseStep^[15] n < n := by sorry
