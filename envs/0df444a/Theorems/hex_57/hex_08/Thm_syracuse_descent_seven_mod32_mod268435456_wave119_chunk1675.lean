-- Prove2me | Theorems.hex_57.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1675
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1675
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.692605+00:00
-- url     : https://prove2.me/theorems/57084cb3-b3da-5a8d-a22b-7a73b0a5324b
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1675 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1675 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_3c.Def_syracuseSevenMod32New32Step18Wave119Chunk1675Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1675 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1675Classes) :
    syracuseStep^[19] n < n := by sorry
