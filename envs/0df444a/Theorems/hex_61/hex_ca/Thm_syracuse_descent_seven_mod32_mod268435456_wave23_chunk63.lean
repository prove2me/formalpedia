-- Prove2me | Theorems.hex_61.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk63
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk63
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.161255+00:00
-- url     : https://prove2.me/theorems/61ca460a-7ef7-5b87-9211-fc666ad39049
-- title:
--   Syracuse 15-step descent, wave 23 chunk 63 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 63 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_82.hex_2c.Def_syracuseSevenMod32New30Step14Wave23Chunk63Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk63 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk63Classes) :
    syracuseStep^[15] n < n := by sorry
