-- Prove2me | Theorems.hex_c8.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk156
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk156
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:33.315151+00:00
-- url     : https://prove2.me/theorems/c855c8a5-4a2c-5527-aa98-b72260d9709d
-- title:
--   Syracuse 15-step descent, wave 43 chunk 156 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 156 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_21.Def_syracuseSevenMod32New32Step18Wave43Chunk156Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk156 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk156Classes) :
    syracuseStep^[19] n < n := by sorry
