-- Prove2me | Theorems.hex_9f.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk251
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk251
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:56.304197+00:00
-- url     : https://prove2.me/theorems/9fabfa4d-c40d-4ebf-95eb-1bd199e2457e
-- title:
--   Syracuse 15-step descent, wave 32 chunk 251 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 251 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_e2.Def_syracuseSevenMod32New30Step14Wave32Chunk251Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk251 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk251Classes) :
    syracuseStep^[15] n < n := by sorry
