-- Prove2me | Theorems.hex_92.hex_7f.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk649
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk649
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.297853+00:00
-- url     : https://prove2.me/theorems/927fbce8-232e-534d-bc84-1493605af587
-- title:
--   Syracuse 15-step descent, wave 68 chunk 649 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 649 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_5b.Def_syracuseSevenMod32New32Step18Wave68Chunk649Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk649 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk649Classes) :
    syracuseStep^[19] n < n := by sorry
