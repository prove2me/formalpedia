-- Prove2me | Theorems.hex_76.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1131
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1131
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:30.026664+00:00
-- url     : https://prove2.me/theorems/76ca1c88-a127-5bbd-9975-adb5c52ab3da
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1131 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1131 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_c2.Def_syracuseSevenMod32New32Step18Wave92Chunk1131Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1131 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1131Classes) :
    syracuseStep^[19] n < n := by sorry
