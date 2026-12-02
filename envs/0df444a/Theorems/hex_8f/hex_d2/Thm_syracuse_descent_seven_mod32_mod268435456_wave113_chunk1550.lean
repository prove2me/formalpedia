-- Prove2me | Theorems.hex_8f.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1550
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1550
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.310176+00:00
-- url     : https://prove2.me/theorems/8fd29614-cf5c-56b3-ba89-4175886dbfd6
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1550 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1550 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_66.Def_syracuseSevenMod32New32Step18Wave113Chunk1550Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1550 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1550Classes) :
    syracuseStep^[19] n < n := by sorry
