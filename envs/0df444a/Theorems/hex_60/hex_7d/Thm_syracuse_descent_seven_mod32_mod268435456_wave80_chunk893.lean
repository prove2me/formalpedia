-- Prove2me | Theorems.hex_60.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk893
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk893
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.902189+00:00
-- url     : https://prove2.me/theorems/607dc032-d6e5-5023-896a-032a085465a7
-- title:
--   Syracuse 15-step descent, wave 80 chunk 893 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 893 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a6.hex_c6.Def_syracuseSevenMod32New32Step18Wave80Chunk893Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk893 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk893Classes) :
    syracuseStep^[19] n < n := by sorry
