-- Prove2me | Theorems.hex_c9.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk952
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk952
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.584207+00:00
-- url     : https://prove2.me/theorems/c96ba827-8830-54ef-a863-6a6fb26248e4
-- title:
--   Syracuse 15-step descent, wave 83 chunk 952 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 952 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_96.Def_syracuseSevenMod32New32Step18Wave83Chunk952Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk952 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk952Classes) :
    syracuseStep^[19] n < n := by sorry
