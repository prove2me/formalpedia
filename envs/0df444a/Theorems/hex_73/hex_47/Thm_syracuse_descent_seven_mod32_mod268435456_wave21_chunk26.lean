-- Prove2me | Theorems.hex_73.hex_47.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk26
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk26
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.291176+00:00
-- url     : https://prove2.me/theorems/73472447-7f32-51df-a8dc-ff7c81974f43
-- title:
--   Syracuse 15-step descent, wave 21 chunk 26 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 26 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_a7.Def_syracuseSevenMod32New30Step14Wave21Chunk26Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk26 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk26Classes) :
    syracuseStep^[15] n < n := by sorry
