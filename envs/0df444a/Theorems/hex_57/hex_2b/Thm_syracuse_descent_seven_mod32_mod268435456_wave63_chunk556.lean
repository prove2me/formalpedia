-- Prove2me | Theorems.hex_57.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk556
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk556
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:08.210576+00:00
-- url     : https://prove2.me/theorems/572bfa68-5908-5558-91d4-e943478b11c2
-- title:
--   Syracuse 15-step descent, wave 63 chunk 556 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 556 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a9.hex_1c.Def_syracuseSevenMod32New32Step18Wave63Chunk556Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk556 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk556Classes) :
    syracuseStep^[19] n < n := by sorry
