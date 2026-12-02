-- Prove2me | Theorems.hex_da.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk510
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk510
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:05.968871+00:00
-- url     : https://prove2.me/theorems/daedfc2d-32cb-485b-b0fe-3e8146d2af0b
-- title:
--   Syracuse 15-step descent, wave 61 chunk 510 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 510 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_a2.Def_syracuseSevenMod32New32Step18Wave61Chunk510Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk510 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk510Classes) :
    syracuseStep^[19] n < n := by sorry
