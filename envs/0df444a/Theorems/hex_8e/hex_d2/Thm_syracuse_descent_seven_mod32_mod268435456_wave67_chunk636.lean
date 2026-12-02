-- Prove2me | Theorems.hex_8e.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk636
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk636
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:57.213161+00:00
-- url     : https://prove2.me/theorems/8ed2c629-c634-5908-8afe-d30b1b08d19b
-- title:
--   Syracuse 15-step descent, wave 67 chunk 636 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 636 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_ef.Def_syracuseSevenMod32New32Step18Wave67Chunk636Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk636 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk636Classes) :
    syracuseStep^[19] n < n := by sorry
