-- Prove2me | Theorems.hex_7b.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk320
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk320
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:27.247072+00:00
-- url     : https://prove2.me/theorems/7bbdfc5f-9ce6-586e-b78b-0a519b42a64c
-- title:
--   Syracuse 15-step descent, wave 35 chunk 320 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 320 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dd.hex_63.Def_syracuseSevenMod32New30Step14Wave35Chunk320Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk320 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk320Classes) :
    syracuseStep^[15] n < n := by sorry
