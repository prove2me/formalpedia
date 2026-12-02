-- Prove2me | Theorems.hex_69.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk81
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk81
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:33.837123+00:00
-- url     : https://prove2.me/theorems/69bd3e72-7236-5f8c-9a1c-efc86b5b15ba
-- title:
--   Syracuse 15-step descent, wave 24 chunk 81 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 81 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f1.hex_1e.Def_syracuseSevenMod32New30Step14Wave24Chunk81Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk81 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk81Classes) :
    syracuseStep^[15] n < n := by sorry
