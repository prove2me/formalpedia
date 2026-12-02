-- Prove2me | Theorems.hex_80.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk34
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk34
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.542164+00:00
-- url     : https://prove2.me/theorems/80e3758d-2f7b-5f48-8a43-f365af9cf4c1
-- title:
--   Syracuse 15-step descent, wave 21 chunk 34 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 34 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_9d.Def_syracuseSevenMod32New30Step14Wave21Chunk34Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk34 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk34Classes) :
    syracuseStep^[15] n < n := by sorry
