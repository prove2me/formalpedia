-- Prove2me | Theorems.hex_d0.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk782
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk782
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:36.823618+00:00
-- url     : https://prove2.me/theorems/d0ed3fd5-16f5-5567-8464-555ae1fab6c0
-- title:
--   Syracuse 15-step descent, wave 75 chunk 782 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 782 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_29.hex_96.Def_syracuseSevenMod32New32Step18Wave75Chunk782Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk782 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk782Classes) :
    syracuseStep^[19] n < n := by sorry
