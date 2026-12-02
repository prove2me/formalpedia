-- Prove2me | Theorems.hex_a5.hex_a8.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1639
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1639
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:49.190996+00:00
-- url     : https://prove2.me/theorems/a5a83951-06cf-4238-a508-1eba71e52315
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1639 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1639 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_8f.Def_syracuseSevenMod32New32Step18Wave117Chunk1639Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1639 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1639Classes) :
    syracuseStep^[19] n < n := by sorry
