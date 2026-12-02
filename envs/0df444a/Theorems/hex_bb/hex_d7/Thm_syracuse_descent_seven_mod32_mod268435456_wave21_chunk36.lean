-- Prove2me | Theorems.hex_bb.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk36
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk36
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:58.059312+00:00
-- url     : https://prove2.me/theorems/bbd7c385-b888-51ec-b44e-080a339a86ea
-- title:
--   Syracuse 15-step descent, wave 21 chunk 36 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 36 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_1d.Def_syracuseSevenMod32New30Step14Wave21Chunk36Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk36 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk36Classes) :
    syracuseStep^[15] n < n := by sorry
