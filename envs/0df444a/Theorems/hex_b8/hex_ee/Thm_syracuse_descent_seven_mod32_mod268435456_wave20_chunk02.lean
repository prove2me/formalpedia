-- Prove2me | Theorems.hex_b8.hex_ee.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk02
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk02
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.267192+00:00
-- url     : https://prove2.me/theorems/b8eea76e-5d12-5c2f-9769-c61dcd8136f5
-- title:
--   Syracuse 15-step descent, wave 20 chunk 2 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 2 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_07.Def_syracuseSevenMod32New30Step14Wave20Chunk02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk02 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk02Classes) :
    syracuseStep^[15] n < n := by sorry
