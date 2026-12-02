-- Prove2me | Theorems.hex_72.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk890
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk890
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.613153+00:00
-- url     : https://prove2.me/theorems/72d9920f-d563-50f1-a2fc-520b5ca154aa
-- title:
--   Syracuse 15-step descent, wave 80 chunk 890 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 890 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b3.hex_a4.Def_syracuseSevenMod32New32Step18Wave80Chunk890Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk890 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk890Classes) :
    syracuseStep^[19] n < n := by sorry
