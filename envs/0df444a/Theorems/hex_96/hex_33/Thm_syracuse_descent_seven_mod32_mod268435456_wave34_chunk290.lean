-- Prove2me | Theorems.hex_96.hex_33.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk290
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk290
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.415557+00:00
-- url     : https://prove2.me/theorems/96339a72-7a25-54dc-b124-67702361e870
-- title:
--   Syracuse 15-step descent, wave 34 chunk 290 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 290 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_a7.Def_syracuseSevenMod32New30Step14Wave34Chunk290Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk290 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk290Classes) :
    syracuseStep^[15] n < n := by sorry
