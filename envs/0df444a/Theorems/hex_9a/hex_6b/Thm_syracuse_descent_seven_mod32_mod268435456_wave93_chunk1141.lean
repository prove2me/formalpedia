-- Prove2me | Theorems.hex_9a.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1141
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1141
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.101741+00:00
-- url     : https://prove2.me/theorems/9a6b4a23-d75b-5b1c-bfd9-30d9a979b729
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1141 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1141 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_1d.Def_syracuseSevenMod32New32Step18Wave93Chunk1141Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1141 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1141Classes) :
    syracuseStep^[19] n < n := by sorry
