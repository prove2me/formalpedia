-- Prove2me | Theorems.hex_84.hex_13.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk251
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk251
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.048162+00:00
-- url     : https://prove2.me/theorems/8413e01c-8faa-57e1-bbca-6eada613fe2f
-- title:
--   Syracuse 15-step descent, wave 48 chunk 251 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 251 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_cf.Def_syracuseSevenMod32New32Step18Wave48Chunk251Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk251 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk251Classes) :
    syracuseStep^[19] n < n := by sorry
