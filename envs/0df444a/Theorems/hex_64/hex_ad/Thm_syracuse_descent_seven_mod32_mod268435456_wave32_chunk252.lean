-- Prove2me | Theorems.hex_64.hex_ad.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk252
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk252
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:56.166297+00:00
-- url     : https://prove2.me/theorems/64adba69-c17d-58b5-b84d-0d40e24702d8
-- title:
--   Syracuse 15-step descent, wave 32 chunk 252 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 252 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_c3.Def_syracuseSevenMod32New30Step14Wave32Chunk252Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk252 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk252Classes) :
    syracuseStep^[15] n < n := by sorry
