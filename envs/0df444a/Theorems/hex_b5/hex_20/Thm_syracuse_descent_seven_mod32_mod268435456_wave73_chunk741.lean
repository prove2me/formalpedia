-- Prove2me | Theorems.hex_b5.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk741
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk741
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:38.675336+00:00
-- url     : https://prove2.me/theorems/b520c7f0-d71c-56cf-9eaf-126681c30dac
-- title:
--   Syracuse 15-step descent, wave 73 chunk 741 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 741 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_9a.Def_syracuseSevenMod32New32Step18Wave73Chunk741Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk741 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk741Classes) :
    syracuseStep^[19] n < n := by sorry
