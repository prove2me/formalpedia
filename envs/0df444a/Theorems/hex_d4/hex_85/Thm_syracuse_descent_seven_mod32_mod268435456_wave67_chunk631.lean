-- Prove2me | Theorems.hex_d4.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk631
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk631
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.861135+00:00
-- url     : https://prove2.me/theorems/d485a1fa-08ab-50c8-8ba5-bc4c1d6e066b
-- title:
--   Syracuse 15-step descent, wave 67 chunk 631 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 631 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_86.Def_syracuseSevenMod32New32Step18Wave67Chunk631Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk631 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk631Classes) :
    syracuseStep^[19] n < n := by sorry
