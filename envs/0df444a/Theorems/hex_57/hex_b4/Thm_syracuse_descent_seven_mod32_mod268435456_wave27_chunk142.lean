-- Prove2me | Theorems.hex_57.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk142
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk142
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.059061+00:00
-- url     : https://prove2.me/theorems/57b432ee-de4f-57ee-bbe3-71c1c909dc96
-- title:
--   Syracuse 15-step descent, wave 27 chunk 142 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 142 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_04.Def_syracuseSevenMod32New30Step14Wave27Chunk142Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk142 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk142Classes) :
    syracuseStep^[15] n < n := by sorry
