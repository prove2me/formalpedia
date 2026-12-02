-- Prove2me | Theorems.hex_a3.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk307
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk307
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.13191+00:00
-- url     : https://prove2.me/theorems/a374ff28-c625-5216-a1c3-799b1b6b0bda
-- title:
--   Syracuse 15-step descent, wave 35 chunk 307 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 307 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_ab.Def_syracuseSevenMod32New30Step14Wave35Chunk307Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk307 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk307Classes) :
    syracuseStep^[15] n < n := by sorry
