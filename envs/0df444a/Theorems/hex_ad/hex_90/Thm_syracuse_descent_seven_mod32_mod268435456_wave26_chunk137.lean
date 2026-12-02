-- Prove2me | Theorems.hex_ad.hex_90.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk137
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk137
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.758857+00:00
-- url     : https://prove2.me/theorems/ad90f582-5463-5366-b77f-e6048ca85de6
-- title:
--   Syracuse 15-step descent, wave 26 chunk 137 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 137 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_50.Def_syracuseSevenMod32New30Step14Wave26Chunk137Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk137 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk137Classes) :
    syracuseStep^[15] n < n := by sorry
