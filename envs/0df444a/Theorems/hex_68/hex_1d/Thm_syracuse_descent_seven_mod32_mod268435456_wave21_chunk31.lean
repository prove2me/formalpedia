-- Prove2me | Theorems.hex_68.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk31
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk31
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.861154+00:00
-- url     : https://prove2.me/theorems/681db3cc-cfdf-526d-be39-9ea6348303c5
-- title:
--   Syracuse 15-step descent, wave 21 chunk 31 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 31 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_af.hex_54.Def_syracuseSevenMod32New30Step14Wave21Chunk31Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk31 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk31Classes) :
    syracuseStep^[15] n < n := by sorry
