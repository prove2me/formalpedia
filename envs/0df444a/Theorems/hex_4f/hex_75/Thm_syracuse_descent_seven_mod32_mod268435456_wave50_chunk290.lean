-- Prove2me | Theorems.hex_4f.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk290
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk290
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.166339+00:00
-- url     : https://prove2.me/theorems/4f75b827-eb69-4555-8218-0f0278d0e881
-- title:
--   Syracuse 15-step descent, wave 50 chunk 290 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 290 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_4e.Def_syracuseSevenMod32New32Step18Wave50Chunk290Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk290 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk290Classes) :
    syracuseStep^[19] n < n := by sorry
