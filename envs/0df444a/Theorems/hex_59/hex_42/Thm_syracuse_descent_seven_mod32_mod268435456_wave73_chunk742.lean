-- Prove2me | Theorems.hex_59.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk742
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk742
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:38.55176+00:00
-- url     : https://prove2.me/theorems/5942a8e3-eadf-59a5-8e96-f623f9a611a6
-- title:
--   Syracuse 15-step descent, wave 73 chunk 742 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 742 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_e5.Def_syracuseSevenMod32New32Step18Wave73Chunk742Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk742 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk742Classes) :
    syracuseStep^[19] n < n := by sorry
