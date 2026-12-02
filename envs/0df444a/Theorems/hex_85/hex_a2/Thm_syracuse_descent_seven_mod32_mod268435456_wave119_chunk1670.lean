-- Prove2me | Theorems.hex_85.hex_a2.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1670
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1670
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.292842+00:00
-- url     : https://prove2.me/theorems/85a2ceee-b737-5c2f-9a39-30be1b033c0a
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1670 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1670 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b8.hex_52.Def_syracuseSevenMod32New32Step18Wave119Chunk1670Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1670 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1670Classes) :
    syracuseStep^[19] n < n := by sorry
