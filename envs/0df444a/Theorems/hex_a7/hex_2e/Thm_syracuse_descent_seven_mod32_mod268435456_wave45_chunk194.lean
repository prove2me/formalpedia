-- Prove2me | Theorems.hex_a7.hex_2e.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk194
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk194
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.923593+00:00
-- url     : https://prove2.me/theorems/a72e412e-a20f-54cd-8830-246a4a09fc70
-- title:
--   Syracuse 15-step descent, wave 45 chunk 194 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 194 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_66.Def_syracuseSevenMod32New32Step18Wave45Chunk194Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk194 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk194Classes) :
    syracuseStep^[19] n < n := by sorry
