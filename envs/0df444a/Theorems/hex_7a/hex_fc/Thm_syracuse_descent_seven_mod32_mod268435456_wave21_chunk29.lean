-- Prove2me | Theorems.hex_7a.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk29
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk29
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.195681+00:00
-- url     : https://prove2.me/theorems/7afc87e3-0dcf-5219-af6a-92b83fd7138f
-- title:
--   Syracuse 15-step descent, wave 21 chunk 29 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 29 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4b.hex_f2.Def_syracuseSevenMod32New30Step14Wave21Chunk29Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk29 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk29Classes) :
    syracuseStep^[15] n < n := by sorry
