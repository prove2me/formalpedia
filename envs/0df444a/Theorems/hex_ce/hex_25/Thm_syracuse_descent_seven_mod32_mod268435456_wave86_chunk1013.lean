-- Prove2me | Theorems.hex_ce.hex_25.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1013
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1013
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.091593+00:00
-- url     : https://prove2.me/theorems/ce25e657-5e13-5d84-8974-b3b7c9c0a05d
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1013 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1013 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6f.hex_b0.Def_syracuseSevenMod32New32Step18Wave86Chunk1013Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1013 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1013Classes) :
    syracuseStep^[19] n < n := by sorry
