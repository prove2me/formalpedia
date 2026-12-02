-- Prove2me | Theorems.hex_50.hex_1a.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk160
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk160
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:38.162084+00:00
-- url     : https://prove2.me/theorems/501a3235-08de-5139-88c9-97d95301eabf
-- title:
--   Syracuse 15-step descent, wave 27 chunk 160 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 160 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_ba.Def_syracuseSevenMod32New30Step14Wave27Chunk160Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk160 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk160Classes) :
    syracuseStep^[15] n < n := by sorry
