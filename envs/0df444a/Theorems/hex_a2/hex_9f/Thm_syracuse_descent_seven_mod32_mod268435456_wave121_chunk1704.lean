-- Prove2me | Theorems.hex_a2.hex_9f.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1704
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1704
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:42.216834+00:00
-- url     : https://prove2.me/theorems/a29f3efc-f84a-5394-a43e-527723034782
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1704 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1704 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_f8.Def_syracuseSevenMod32New32Step18Wave121Chunk1704Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1704 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1704Classes) :
    syracuseStep^[19] n < n := by sorry
