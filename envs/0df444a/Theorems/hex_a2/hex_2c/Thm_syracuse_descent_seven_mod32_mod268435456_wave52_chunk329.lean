-- Prove2me | Theorems.hex_a2.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk329
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk329
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.551044+00:00
-- url     : https://prove2.me/theorems/a22c6a67-4de0-5ffc-a877-dfa884478f9b
-- title:
--   Syracuse 15-step descent, wave 52 chunk 329 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 329 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_88.Def_syracuseSevenMod32New32Step18Wave52Chunk329Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk329 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk329Classes) :
    syracuseStep^[19] n < n := by sorry
