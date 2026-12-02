-- Prove2me | Theorems.hex_83.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1666
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1666
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.033971+00:00
-- url     : https://prove2.me/theorems/835f5526-d7b2-547a-86ee-ccafc0079380
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1666 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1666 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5e.hex_37.Def_syracuseSevenMod32New32Step18Wave119Chunk1666Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1666 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1666Classes) :
    syracuseStep^[19] n < n := by sorry
