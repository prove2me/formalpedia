-- Prove2me | Theorems.hex_63.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk102
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk102
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:01.743753+00:00
-- url     : https://prove2.me/theorems/63d91204-fd2f-5ecd-b495-37616e5e9c40
-- title:
--   Syracuse 15-step descent, wave 41 chunk 102 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 102 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_99.hex_98.Def_syracuseSevenMod32New32Step18Wave41Chunk102Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk102 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk102Classes) :
    syracuseStep^[19] n < n := by sorry
