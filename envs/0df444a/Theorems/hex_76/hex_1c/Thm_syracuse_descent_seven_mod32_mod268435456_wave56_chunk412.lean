-- Prove2me | Theorems.hex_76.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk412
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk412
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:40.459253+00:00
-- url     : https://prove2.me/theorems/761c94de-fff0-5a7b-9488-b440e022120a
-- title:
--   Syracuse 15-step descent, wave 56 chunk 412 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 412 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_4b.Def_syracuseSevenMod32New32Step18Wave56Chunk412Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk412 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk412Classes) :
    syracuseStep^[19] n < n := by sorry
