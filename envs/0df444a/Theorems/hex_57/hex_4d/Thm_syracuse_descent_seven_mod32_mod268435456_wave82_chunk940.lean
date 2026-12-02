-- Prove2me | Theorems.hex_57.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk940
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk940
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:25.617412+00:00
-- url     : https://prove2.me/theorems/574d26fd-4717-5333-9b7c-3e64a43fb011
-- title:
--   Syracuse 15-step descent, wave 82 chunk 940 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 940 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_c3.Def_syracuseSevenMod32New32Step18Wave82Chunk940Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk940 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk940Classes) :
    syracuseStep^[19] n < n := by sorry
